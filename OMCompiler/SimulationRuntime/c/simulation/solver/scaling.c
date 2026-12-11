/*
 * This file belongs to the OpenModelica Run-Time System
 *
 * Copyright (c) 1998-2026, Open Source Modelica Consortium (OSMC), c/o Linköpings
 * universitet, Department of Computer and Information Science, SE-58183 Linköping, Sweden. All rights
 * reserved.
 *
 * THIS PROGRAM IS PROVIDED UNDER THE TERMS OF THE BSD NEW LICENSE OR THE
 * AGPL VERSION 3 LICENSE OR THE OSMC PUBLIC LICENSE (OSMC-PL) VERSION 1.8. ANY
 * USE, REPRODUCTION OR DISTRIBUTION OF THIS PROGRAM CONSTITUTES RECIPIENT'S
 * ACCEPTANCE OF THE BSD NEW LICENSE OR THE OSMC PUBLIC LICENSE OR THE AGPL
 * VERSION 3, ACCORDING TO RECIPIENTS CHOICE.
 *
 * The OpenModelica software and the OSMC (Open Source Modelica Consortium) Public License
 * (OSMC-PL) are obtained from OSMC, either from the above address, from the URLs:
 * http://www.openmodelica.org or https://github.com/OpenModelica/ or
 * http://www.ida.liu.se/projects/OpenModelica, and in the OpenModelica distribution. GNU
 * AGPL version 3 is obtained from: https://www.gnu.org/licenses/licenses.html#GPL. The BSD NEW
 * License is obtained from: http://www.opensource.org/licenses/BSD-3-Clause.
 *
 * This program is distributed WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE, EXCEPT AS EXPRESSLY
 * SET FORTH IN THE BY RECIPIENT SELECTED SUBSIDIARY LICENSE CONDITIONS OF
 * OSMC-PL.
 *
 */

#include "scaling.h"
#include "nonlinearSystem.h"
#include "model_help.h"
#include "../options.h"

#if defined(OMC_FMI_RUNTIME)
#include "blaswrap.h"
#endif

#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static const int INT_ONE = 1;
static const double DBL_ONE = 1.0;
static const double DBL_ZERO = 0.0;
static const char CHAR_NO_TRANS = 'N';

/* One retry, unscaled, as the solvers have fallbacks of their own. Linear systems scale
 * only the rows: scaled columns change the row equilibration and so the pivots of the
 * direct solvers. */
static const SCALING_POLICY NLS_ORDER[] = {SCALING_JACOBIAN, SCALING_IDENTITY};
static const SCALING_POLICY LS_ORDER[] = {SCALING_ROW, SCALING_IDENTITY};
static const SCALING_POLICY NO_SCALING_ORDER[] = {SCALING_IDENTITY};
#define SCALING_ATTEMPTS (int)(sizeof(NLS_ORDER) / sizeof(*NLS_ORDER))

/* Bound of the scaled residual of a solution: it catches a false success of a solver,
 * which decides the accuracy itself. */
#define SCALING_SANITY_TOL 1e-4

extern void dscal_(const int *n, const double *alpha, double *x, const int *incX);
extern double enorm_(const int *n, const double *x);
extern void dgemv_(const char *trans, const int *m, const int *n,
                   const double *alpha, const double *a, const int *ldA,
                   const double *x, const int *incX,
                   const double *beta, double *y, const int *incY);

typedef struct SCALING_WORK
{
  SCALING_BINDING binding;
  JACOBIAN *jacobian;
  SYSTEM_MATRIX physicalMatrix;
  double *storage;
  double *xScale;
  double *xInverse;
  double *fInverse;
  double *accuracy;
  double *x;
  double *f;
  double *point;
  double *trial;
  double *residual;
  double *steps;
  double *origin;
  double *rhs;
  double *jacobianValues;
  double *scalingX;
  double *lastX;
  double *lastF;
  modelica_boolean *lastRelations;
  double parameter;
  double fixedParameter;
  int jacobianLeadingDimension;
  modelica_boolean referenceValid;
  modelica_boolean jacobianValid;
  modelica_boolean jacobianReusable;
  modelica_boolean lastValid;
  modelica_boolean lastContinuous;
  modelica_boolean numerical;
} SCALING_WORK;

static void vecScale(int n, const double *vec, const double *scale, double *result)
{
  for (int i = 0; i < n; i++)
    result[i] = vec[i] * scale[i];
}

static void vecInverse(int n, const double *vec, double *result)
{
  for (int i = 0; i < n; i++)
    result[i] = 1.0 / vec[i];
}

/* Inf and NaN are the values whose exponent bits are all set. */
static int vecFinite(int n, const double *vec)
{
  const uint64_t exponent = UINT64_C(0x7FF0000000000000);
  int finite = 1;
  for (int i = 0; i < n; i++)
  {
    uint64_t bits;
    memcpy(&bits, vec + i, sizeof(bits));
    finite &= (bits & exponent) != exponent;
  }
  return finite;
}

static void matrixCopy(const SYSTEM_MATRIX *source, SYSTEM_MATRIX *target)
{
  if (source->format == OMC_MATRIX_DENSE && target->format == OMC_MATRIX_DENSE)
  {
    for (int j = 0; j < target->columns; j++)
      memcpy(target->values + j * target->leadingDimension,
             source->values + j * source->leadingDimension, target->rows * sizeof(double));
  }
  else if (source->format == OMC_MATRIX_SPARSE && target->format == OMC_MATRIX_SPARSE)
    memcpy(target->values, source->values, source->pattern->leadindex[target->columns] * sizeof(double));
  else if (target->format == OMC_MATRIX_DENSE)
  {
    memset(target->values, 0, (size_t)target->leadingDimension * target->columns * sizeof(double));
    for (int j = 0; j < target->columns; j++)
      for (unsigned int k = source->pattern->leadindex[j]; k < source->pattern->leadindex[j + 1]; k++)
        target->values[source->pattern->index[k] + j * target->leadingDimension] = source->values[k];
  }
  else
    for (int j = 0; j < target->columns; j++)
      for (unsigned int k = target->pattern->leadindex[j]; k < target->pattern->leadindex[j + 1]; k++)
        target->values[k] = source->values[target->pattern->index[k] + j * source->leadingDimension];
}

static void matrixScale(SYSTEM_MATRIX *matrix, const double *rows, const double *columns)
{
  if (matrix->format == OMC_MATRIX_DENSE)
  {
    if (columns)
      for (int j = 0; j < matrix->columns; j++)
        dscal_(&matrix->rows, columns + j, matrix->values + j * matrix->leadingDimension, &INT_ONE);
    if (rows)
      for (int i = 0; i < matrix->rows; i++)
        dscal_(&matrix->columns, rows + i, matrix->values + i, &matrix->leadingDimension);
  }
  else
    for (int j = 0; j < matrix->columns; j++)
      for (unsigned int k = matrix->pattern->leadindex[j]; k < matrix->pattern->leadindex[j + 1]; k++)
        matrix->values[k] *= (columns ? columns[j] : 1.0) * (rows ? rows[matrix->pattern->index[k]] : 1.0);
}

/* The maximum or, with sum, the sum of the absolute values of each row; not finite if an entry is not */
static void matrixRowNorm(const SYSTEM_MATRIX *matrix, double *norm, modelica_boolean sum)
{
  memset(norm, 0, matrix->rows * sizeof(double));
  for (int j = 0; j < matrix->columns; j++)
  {
    const unsigned int begin = matrix->format == OMC_MATRIX_DENSE ? 0 : matrix->pattern->leadindex[j];
    const unsigned int end = matrix->format == OMC_MATRIX_DENSE ? matrix->rows : matrix->pattern->leadindex[j + 1];
    for (unsigned int k = begin; k < end; k++)
    {
      const int i = matrix->format == OMC_MATRIX_DENSE ? (int)k : (int)matrix->pattern->index[k];
      const double value = fabs(matrix->format == OMC_MATRIX_DENSE
        ? matrix->values[i + j * matrix->leadingDimension] : matrix->values[k]);
      norm[i] = sum ? norm[i] + value : value > norm[i] || isnan(value) ? value : norm[i];
    }
  }
}

/* The columns of the row-equilibrated matrix: columns[j] = 1 / max_i |a_ij| / rowMax[i] */
static void columnEquilibration(const SYSTEM_MATRIX *matrix, double *rowMax, double *columns)
{
  matrixRowNorm(matrix, rowMax, FALSE);
  for (int j = 0; j < matrix->columns; j++)
  {
    double maximum = 0.0;
    if (matrix->format == OMC_MATRIX_DENSE)
    {
      for (int i = 0; i < matrix->rows; i++)
        if (rowMax[i] > 0.0)
          maximum = fmax(maximum, fabs(matrix->values[i + j * matrix->leadingDimension]) / rowMax[i]);
    }
    else
      for (unsigned int k = matrix->pattern->leadindex[j]; k < matrix->pattern->leadindex[j + 1]; k++)
        if (rowMax[matrix->pattern->index[k]] > 0.0)
          maximum = fmax(maximum, fabs(matrix->values[k]) / rowMax[matrix->pattern->index[k]]);
    columns[j] = maximum > 0.0 ? 1.0 / maximum : 1.0;
  }
}

static SYSTEM_MATRIX scalingMatrix(const SCALING_BINDING *binding)
{
  const SPARSE_PATTERN *pattern = binding->nls
    ? binding->nls->sparsePattern : binding->ls->sparsePattern;
  SYSTEM_MATRIX matrix = {.rows = binding->size,
    .columns = binding->size + (binding->nls && binding->nls->initHomotopy ? 1 : 0),
    .leadingDimension = binding->size, .pattern = pattern,
    .format = binding->nls ? binding->nls->matrixFormat : binding->ls->matrixFormat};
  if (!pattern || matrix.columns != matrix.rows)
    matrix.format = OMC_MATRIX_DENSE;
  return matrix;
}

static SCALING_DATA *scalingAllocate(const SCALING_BINDING *binding)
{
  SCALING_DATA *scaled = calloc(1, sizeof(SCALING_DATA));
  SCALING_WORK *work = calloc(1, sizeof(SCALING_WORK));
  assertStreamPrint(NULL, scaled && work, "Could not allocate scaling data.");
  scaled->work = work;
  work->binding = *binding;
  work->jacobian = binding->jacobian;
  scaled->matrix = scalingMatrix(binding);
  scaled->size = binding->size;
  scaled->columns = scaled->matrix.columns;
  const int stride = scaled->size + 1;
  work->storage = calloc((size_t)25 * stride, sizeof(double));
  assertStreamPrint(NULL, work->storage != NULL, "Could not allocate scaling vectors.");
  double *vec = work->storage;
  scaled->nlsx = vec; vec += stride;
  scaled->nlsxOld = vec; vec += stride;
  scaled->nlsxExtrapolation = vec; vec += stride;
  scaled->resValues = vec; vec += stride;
  scaled->positiveNominal = vec; vec += stride;
  scaled->nominalSign = vec; vec += stride;
  scaled->min = vec; vec += stride;
  scaled->max = vec; vec += stride;
  scaled->rhs = vec; vec += stride;
  scaled->fixedPoint = vec; vec += stride;
  work->xScale = vec; vec += stride;
  work->xInverse = vec; vec += stride;
  work->fInverse = vec; vec += stride;
  work->accuracy = vec; vec += stride;
  work->x = vec; vec += stride;
  work->f = vec; vec += stride;
  work->point = vec; vec += stride;
  work->trial = vec; vec += stride;
  work->residual = vec; vec += stride;
  work->steps = vec; vec += stride;
  work->origin = vec; vec += stride;
  work->scalingX = vec; vec += stride;
  work->lastX = vec; vec += stride;
  work->lastF = vec; vec += stride;
  work->rhs = vec;
  const long relations = binding->userData.data->modelData->nRelations;
  work->lastRelations = calloc(relations ? relations : 1, sizeof(modelica_boolean));
  if (binding->nls)
    scaled->casualTearingSet = binding->nls->strictTearingFunctionCall != NULL;
  scaled->sparsePattern = scaled->matrix.pattern;
  const size_t entries = scaled->matrix.format == OMC_MATRIX_DENSE
    ? (size_t)scaled->size * scaled->columns : scaled->sparsePattern->nnz;
  scaled->matrix.values = calloc(entries ? entries : 1, sizeof(double));
  if (work->jacobian && scaled->matrix.format == OMC_MATRIX_DENSE)
  {
    work->jacobianLeadingDimension = fmin(work->jacobian->sizeRows, work->jacobian->sizeCols);
    work->jacobianValues = calloc((size_t)work->jacobianLeadingDimension * work->jacobian->sizeCols, sizeof(double));
  }
  return scaled;
}

void scalingFree(SCALING_DATA *scaled)
{
  if (!scaled)
    return;
  free(scaled->work->jacobianValues);
  free(scaled->work->lastRelations);
  free(scaled->work->storage);
  free(scaled->work);
  free(scaled->matrix.values);
  free(scaled);
}

static int scalingPhysicalResidual(const SCALING_DATA *scaled, double *f)
{
  SCALING_WORK *work = scaled->work;
  SCALING_BINDING *binding = &work->binding;
  threadData_t *threadData = binding->userData.threadData;
  SIMULATION_INFO *info = binding->userData.data->simulationInfo;
  const size_t relations = binding->userData.data->modelData->nRelations * sizeof(modelica_boolean);
  const size_t point = (scaled->size + 1) * sizeof(double);
  const int flag = 1;
  int status = 1;
  /* The model state is that of the last evaluation: at the same point with
   * the same relations it gives the same residual. */
  if (work->lastValid && work->lastContinuous == info->solveContinuous &&
      !memcmp(work->x, work->lastX, point) &&
      (!relations || !memcmp(info->relationsPre, work->lastRelations, relations)))
  {
    memcpy(f, work->lastF, scaled->size * sizeof(double));
    return 0;
  }
  work->lastValid = FALSE;
  OMC_TRY_INTERNAL(simulationJumpBuffer)
  if (binding->nls)
  {
    binding->nls->numberOfFEval++;
    NONLINEAR_SYSTEM_DATA *nls = binding->nls;
    if (nls->residualFuncConstraints)
      status = nls->residualFuncConstraints(&binding->userData, work->x, f, &flag);
    else if (nls->residualFunc)
    {
      nls->residualFunc(&binding->userData, work->x, f, &flag);
      status = 0;
    }
  }
  else
  {
    binding->ls->residualFunc(&binding->userData, work->x, f, &flag);
    status = 0;
  }
  if (OMC_ERROR_RAISED())
  {
    OMC_ERROR_CLEAR();
    status = 1;
  }
  OMC_CATCH_INTERNAL(simulationJumpBuffer)
  if (status)
    return SCALING_EVAL_FAILED;
  if (!vecFinite(scaled->size, f))
    return SCALING_NOT_FINITE;
  memcpy(work->lastX, work->x, point);
  memcpy(work->lastF, f, scaled->size * sizeof(double));
  if (relations)
    memcpy(work->lastRelations, info->relationsPre, relations);
  work->lastContinuous = info->solveContinuous;
  work->lastValid = TRUE;
  return 0;
}

static double scalingParameter(const SCALING_DATA *scaled, const double *z)
{
  const SCALING_WORK *work = scaled->work;
  return work->binding.nls && work->binding.nls->initHomotopy ? z[scaled->size] : work->fixedParameter;
}

static void scalingRestore(const SCALING_DATA *scaled, const double *x)
{
  SCALING_WORK *work = scaled->work;
  if (work->binding.ls && !work->binding.ls->method)
    return;
  memcpy(work->x, x, scaled->size * sizeof(double));
  work->x[scaled->size] = work->fixedParameter;
  scalingPhysicalResidual(scaled, work->f);
}

static void matrixVector(const SYSTEM_MATRIX *matrix, const double *x, double *y);

int scalingResidual(const SCALING_DATA *scaled, const double *z, double *g)
{
  SCALING_WORK *work = scaled->work;
  if (work->binding.ls && !work->binding.ls->method)
  {
    matrixVector(&scaled->matrix, z, g);
    for (int i = 0; i < scaled->size; i++)
      g[i] -= scaled->rhs[i];
    return vecFinite(scaled->size, g) ? 0 : SCALING_NOT_FINITE;
  }
  vecScale(scaled->size, z, work->xScale, work->x);
  work->x[scaled->size] = scalingParameter(scaled, z);
  const int status = scalingPhysicalResidual(scaled, work->f);
  if (status == SCALING_EVAL_FAILED)
    return status;
  vecScale(scaled->size, work->f, work->fInverse, g);
  return vecFinite(scaled->size, g) ? 0 : SCALING_NOT_FINITE;
}

static int scalingUnweightedResidual(const void *context, const double *z, double *f)
{
  const SCALING_DATA *scaled = context;
  SCALING_WORK *work = scaled->work;
  vecScale(scaled->size, z, work->xScale, work->x);
  work->x[scaled->size] = scalingParameter(scaled, z);
  return scalingPhysicalResidual(scaled, f);
}

static int scalingComputeJacobian(const SCALING_DATA *scaled, const double *z, modelica_boolean numerical)
{
  SCALING_WORK *work = scaled->work;
  SYSTEM_MATRIX view = scaled->matrix;
  SYSTEM_MATRIX *matrix = &view;
  memcpy(work->point, z, scaled->size * sizeof(double));
  work->point[scaled->size] = scalingParameter(scaled, z);
  int status = scalingUnweightedResidual(scaled, work->point, work->f);
  if (status == SCALING_EVAL_FAILED)
    return status;
  if (work->jacobian && !numerical)
  {
    threadData_t *threadData = work->binding.userData.threadData;
    NONLINEAR_SYSTEM_DATA *nls = work->binding.nls;
    double *savedX = nls->nlsx;
    nls->nlsx = work->x;
    status = SCALING_EVAL_FAILED;
    OMC_TRY_INTERNAL(simulationJumpBuffer)
    evalJacobian(work->binding.userData.data, threadData, work->jacobian, NULL,
      work->jacobianValues ? work->jacobianValues : matrix->values, matrix->format == OMC_MATRIX_DENSE);
    if (OMC_ERROR_RAISED())
      OMC_ERROR_CLEAR();
    else
      status = 0;
    OMC_CATCH_INTERNAL(simulationJumpBuffer)
    nls->nlsx = savedX;
    if (status)
      return status;
    if (work->jacobianValues)
    {
      SYSTEM_MATRIX physical = *matrix;
      physical.values = work->jacobianValues;
      physical.leadingDimension = work->jacobianLeadingDimension;
      matrixCopy(&physical, matrix);
    }
    matrixScale(matrix, NULL, work->xScale);
  }
  else
    status = evalNumericalJacobian(scalingUnweightedResidual, scaled, work->point, work->f,
      scaled->min, scaled->max, matrix, work->trial, work->residual, work->steps);
  const size_t entries = matrix->format == OMC_MATRIX_DENSE
    ? (size_t)matrix->leadingDimension * matrix->columns : matrix->pattern->leadindex[matrix->columns];
  if (status)
    return status;
  return vecFinite(entries, matrix->values) ? 0 : SCALING_NOT_FINITE;
}

static int scalingEvaluateJacobian(const SCALING_DATA *scaled, const double *z, modelica_boolean numerical)
{
  NONLINEAR_SYSTEM_DATA *system = scaled->work->binding.nls;
  rt_ext_tp_tick(&system->jacobianTimeClock);
  const int status = scalingComputeJacobian(scaled, z, numerical);
  system->jacobianTime += rt_ext_tp_tock(&system->jacobianTimeClock);
  system->numberOfJEval++;
  return status;
}

int scalingJacobian(const SCALING_DATA *scaled, const double *z,
                     SYSTEM_MATRIX *matrix, modelica_boolean numerical)
{
  SCALING_WORK *work = scaled->work;
  int status = 0;
  if (!work->jacobianValid || !work->jacobianReusable || work->numerical != numerical ||
      work->parameter != scalingParameter(scaled, z) ||
      memcmp(z, work->point, scaled->size * sizeof(double)))
  {
    work->jacobianValid = FALSE;
    status = scalingEvaluateJacobian(scaled, z, numerical);
    if (status == SCALING_EVAL_FAILED)
      return status;
    SYSTEM_MATRIX view = scaled->matrix;
    matrixScale(&view, work->fInverse, NULL);
    work->parameter = work->point[scaled->size];
    work->numerical = numerical;
    work->jacobianValid = !status;
  }
  matrixCopy(&scaled->matrix, matrix);
  work->jacobianReusable = FALSE;
  return status;
}

static void scalingVariables(SCALING_DATA *scaled, SCALING_POLICY policy,
                             const double *nominal, const double *sign,
                             const double *lower, const double *upper, const double *x,
                             const double *columns, modelica_boolean reuse)
{
  SCALING_WORK *work = scaled->work;
  if (!reuse)
  {
    for (int j = 0; j < scaled->size; j++)
    {
      work->xScale[j] = policy == SCALING_JACOBIAN ? fmax(nominal[j], fabs(x[j]))
        : policy == SCALING_NOMINAL ? nominal[j]
        : policy == SCALING_ROW_COLUMN ? columns[j] : 1.0;
      work->xScale[j] = fmax(DBL_MIN, work->xScale[j]);
    }
    work->xScale[scaled->size] = 1.0;
    vecInverse(scaled->size + 1, work->xScale, work->xInverse);
    scaled->xInverseNorm = enorm_(&scaled->size, work->xInverse);
  }
  for (int j = 0; j < scaled->size; j++)
    scaled->nominalSign[j] = sign ? sign[j] : 1.0;
  vecScale(scaled->size, nominal, work->xInverse, scaled->positiveNominal);
  vecScale(scaled->size, lower, work->xInverse, scaled->min);
  vecScale(scaled->size, upper, work->xInverse, scaled->max);
  scaled->min[scaled->size] = -DBL_MAX;
  scaled->max[scaled->size] = DBL_MAX;
}

/* No solver is needed if the start point meets 1e-2 * ftol, the start check of the solvers. */
static SCALING_STATE scalingStart(SCALING_DATA *scaled)
{
  SCALING_WORK *work = scaled->work;
  const int n = scaled->size;
  if (work->binding.nls->initHomotopy || !work->referenceValid)
    return SCALING_READY;
  const double *z = work->binding.userData.data->simulationInfo->discreteCall
    ? scaled->nlsx : scaled->nlsxExtrapolation;
  vecScale(n, z, work->xScale, work->x);
  work->x[n] = work->fixedParameter;
  if (scalingPhysicalResidual(scaled, work->f))
    return SCALING_READY;
  for (int i = 0; i < n; i++)
    if (fabs(work->f[i] * work->accuracy[i]) > 1e-2 * scaled->ftol)
      return SCALING_READY;
  memmove(scaled->nlsx, z, (n + 1) * sizeof(double));
  return SCALING_SOLVED;
}

SCALING_STATE scalingPrepare(SCALING_DATA **slot, const SCALING_BINDING *binding)
{
  if (binding && *slot)
  {
    const SYSTEM_MATRIX matrix = scalingMatrix(binding);
    const SCALING_DATA *scaled = *slot;
    if (scaled->size != matrix.rows || scaled->columns != matrix.columns ||
        scaled->matrix.format != matrix.format || scaled->sparsePattern != matrix.pattern ||
        scaled->work->jacobian != binding->jacobian)
    {
      const unsigned long revision = scaled->revision;
      scalingFree(*slot);
      *slot = scalingAllocate(binding);
      (*slot)->revision = revision;
    }
  }
  if (!*slot)
    *slot = scalingAllocate(binding);
  SCALING_DATA *scaled = *slot;
  SCALING_WORK *work = scaled->work;
  work->lastValid = FALSE;
  const int lastAttempt = omc_flag[FLAG_NO_SCALING] ? 0 : SCALING_ATTEMPTS - 1;
  if (!binding && scaled->attempt >= lastAttempt)
    return SCALING_EXHAUSTED;
  if (binding)
  {
    work->binding = *binding;
    work->fixedParameter = binding->userData.data->simulationInfo->lambda;
    const double factor = binding->toleranceFactor > 0.0 ? binding->toleranceFactor : 1.0;
    scaled->ftol = factor * newtonFTol;
    scaled->xtol = factor * newtonXTol;
  }
  if (work->binding.nls)
  {
    /* every policy starts from the guesses of the system, which a failed attempt does not change */
    const NONLINEAR_SYSTEM_DATA *nls = work->binding.nls;
    memcpy(scaled->nlsx, nls->nlsx, scaled->size * sizeof(double));
    memcpy(scaled->nlsxOld, nls->nlsxOld, scaled->size * sizeof(double));
    memcpy(scaled->nlsxExtrapolation, nls->nlsxExtrapolation, scaled->size * sizeof(double));
    const double *start = work->binding.userData.data->simulationInfo->discreteCall
      ? scaled->nlsx : scaled->nlsxExtrapolation;
    memcpy(work->origin, start, scaled->size * sizeof(double));
  }
  else
    memcpy(work->origin, work->binding.solution, scaled->size * sizeof(double));
  const SCALING_POLICY *order = omc_flag[FLAG_NO_SCALING] ? NO_SCALING_ORDER
    : work->binding.nls ? NLS_ORDER : LS_ORDER;
  const SCALING_POLICY initial = order[0];
  /* A solve keeps the scaling of the last one if it starts at the same point, or if the caller asks for it. */
  const modelica_boolean reuseScaling = binding && binding->nls && work->referenceValid &&
    (binding->reuseScaling || (scaled->policy == initial &&
     !memcmp(work->origin, work->scalingX, scaled->size * sizeof(double))));
  const int attempt = reuseScaling ? scaled->attempt : binding ? 0 : scaled->attempt + 1;
  const SCALING_POLICY policy = order[attempt];
  if (binding && !reuseScaling)
    work->referenceValid = FALSE;
  const modelica_boolean reuseMatrix = binding && binding->ls && work->jacobianValid && policy == scaled->policy &&
    binding->userData.data->simulationInfo->currentContext == CONTEXT_SYM_JACOBIAN &&
    binding->userData.data->simulationInfo->currentJacobianEval > 0;
  if (reuseMatrix)
  {
    memcpy(work->rhs, binding->ls->b, scaled->size * sizeof(double));
    vecScale(scaled->size, work->rhs, work->fInverse, scaled->rhs);
    vecScale(scaled->size, work->origin, work->xInverse, scaled->nlsx);
    memcpy(scaled->nlsxOld, scaled->nlsx, scaled->size * sizeof(double));
    memcpy(work->accuracy, work->fInverse, scaled->size * sizeof(double));
    work->referenceValid = TRUE;
    return SCALING_READY;
  }
  work->jacobianValid = FALSE;
  work->jacobianReusable = FALSE;
  if (!reuseScaling)
    scaled->revision++;
  scaled->policy = policy;
  scaled->attempt = attempt;
  modelica_boolean jacobianValid = TRUE;
  /* Rows of JACOBIAN and NOMINAL: 1 + sum_j |J_ij Dx_j|, the size of the terms of the
   * residual; rows of ROW and ROW_COLUMN: max_j |a_ij|, the equilibration for pivoting. */
  const modelica_boolean relative = policy == SCALING_JACOBIAN || policy == SCALING_NOMINAL;
  if (work->binding.nls)
  {
    NONLINEAR_SYSTEM_DATA *nls = work->binding.nls;
    scalingVariables(scaled, policy, nls->positiveNominal, nls->nominalSign,
                     nls->min, nls->max, work->origin, NULL, reuseScaling);
    vecScale(scaled->size, scaled->nlsx, work->xInverse, scaled->nlsx);
    vecScale(scaled->size, scaled->nlsxOld, work->xInverse, scaled->nlsxOld);
    vecScale(scaled->size, scaled->nlsxExtrapolation, work->xInverse, scaled->nlsxExtrapolation);
    scaled->nlsx[scaled->size] = work->fixedParameter;
    scaled->nlsxOld[scaled->size] = work->fixedParameter;
    scaled->nlsxExtrapolation[scaled->size] = work->fixedParameter;
    if (reuseScaling)
      return scalingStart(scaled);
    const double *z = work->binding.userData.data->simulationInfo->discreteCall
      ? scaled->nlsx : scaled->nlsxExtrapolation;
    /* If the model raises at the start point, the scaling comes from the guesses
     * that the solvers try then: varied by 1% and 10%. */
    static const double variation[] = {0.0, 0.01, 0.1};
    jacobianValid = FALSE;
    for (int k = 0; k < 3 && !jacobianValid; k++)
    {
      for (int j = 0; j < scaled->size; j++)
        work->trial[j] = z[j] + fmax(scaled->positiveNominal[j], fabs(z[j])) * j / scaled->size * variation[k];
      work->trial[scaled->size] = z[scaled->size];
      jacobianValid = !scalingEvaluateJacobian(scaled, work->trial, FALSE);
    }
    if (!jacobianValid || memcmp(work->point, z, scaled->size * sizeof(double)))
      scalingRestore(scaled, work->origin);
  }
  else
  {
    LINEAR_SYSTEM_DATA *system = work->binding.ls;
    work->physicalMatrix = (SYSTEM_MATRIX){.format = system->matrixFormat, .rows = scaled->size,
      .columns = scaled->size, .leadingDimension = scaled->size, .values = system->A,
      .pattern = system->sparsePattern};
    if (policy == SCALING_ROW_COLUMN)
      columnEquilibration(&work->physicalMatrix, work->residual, work->steps);
    scalingVariables(scaled, policy, system->positiveNominal, NULL, system->min, system->max,
                     work->origin, work->steps, FALSE);
    matrixCopy(&work->physicalMatrix, &scaled->matrix);
    matrixScale(&scaled->matrix, NULL, work->xScale);
    memcpy(work->rhs, system->b, scaled->size * sizeof(double));
    if (!vecFinite(scaled->size, work->rhs))
      return SCALING_FAILED;
    vecScale(scaled->size, work->origin, work->xInverse, scaled->nlsx);
    memcpy(scaled->nlsxOld, scaled->nlsx, scaled->size * sizeof(double));
  }
  if (jacobianValid)
  {
    SYSTEM_MATRIX variables = scaled->matrix;
    variables.columns = scaled->size;
    matrixRowNorm(&variables, work->fInverse, relative);
    if (!vecFinite(scaled->size, work->fInverse))
      return SCALING_FAILED;
  }
  else
    memset(work->fInverse, 0, scaled->size * sizeof(double));
  for (int i = 0; i < scaled->size; i++)
  {
    if (policy == SCALING_IDENTITY)
      work->fInverse[i] = 1.0;
    else
    {
      if (work->fInverse[i] == 0.0)
        work->fInverse[i] = work->binding.nls && jacobianValid && work->f[i] != 0.0
          ? fabs(work->f[i]) : 1.0;
      /* An absolute and a relative part, as atol + rtol of the integrators: a pure
       * relative residual cannot fall below the rounding noise of its terms. */
      if (relative)
        work->fInverse[i] += 1.0;
    }
    work->fInverse[i] = fmax(DBL_MIN, work->fInverse[i]);
  }
  vecInverse(scaled->size, work->fInverse, work->fInverse);
  /* The physical fixed-point identity becomes Df^-1 Dx. */
  vecScale(scaled->size, work->xScale, work->fInverse, scaled->fixedPoint);
  if (jacobianValid)
    matrixScale(&scaled->matrix, work->fInverse, NULL);
  /* Keep the norm of the start-point check fixed across scaling retries. */
  if (!work->referenceValid)
    memcpy(work->accuracy, work->fInverse, scaled->size * sizeof(double));
  work->referenceValid = jacobianValid;
  if (!work->binding.nls)
    vecScale(scaled->size, work->rhs, work->fInverse, scaled->rhs);
  work->parameter = work->point[scaled->size];
  work->numerical = FALSE;
  work->jacobianValid = jacobianValid;
  work->jacobianReusable = jacobianValid;
  if (!work->binding.nls)
    return SCALING_READY;
  memcpy(work->scalingX, work->origin, scaled->size * sizeof(double));
  return binding ? scalingStart(scaled) : SCALING_READY;
}

static void matrixVector(const SYSTEM_MATRIX *matrix, const double *x, double *y)
{
  if (matrix->format == OMC_MATRIX_DENSE)
    dgemv_(&CHAR_NO_TRANS, &matrix->rows, &matrix->columns, &DBL_ONE,
           matrix->values, &matrix->leadingDimension, x, &INT_ONE, &DBL_ZERO, y, &INT_ONE);
  else
  {
    memset(y, 0, matrix->rows * sizeof(double));
    for (int j = 0; j < matrix->columns; j++)
      for (unsigned int k = matrix->pattern->leadindex[j]; k < matrix->pattern->leadindex[j + 1]; k++)
        y[matrix->pattern->index[k]] += matrix->values[k] * x[j];
  }
}

double scalingLinearResidualNorm(const SCALING_DATA *scaled, const double *z, const double *g)
{
  const SYSTEM_MATRIX *matrix = &scaled->matrix;
  double *terms = scaled->work->trial;
  double sum = 0.0;
  memset(terms, 0, matrix->rows * sizeof(double));
  for (int j = 0; j < matrix->columns; j++)
  {
    if (matrix->format == OMC_MATRIX_DENSE)
      for (int i = 0; i < matrix->rows; i++)
        terms[i] += fabs(matrix->values[i + j * matrix->leadingDimension] * z[j]);
    else
      for (unsigned int k = matrix->pattern->leadindex[j]; k < matrix->pattern->leadindex[j + 1]; k++)
        terms[matrix->pattern->index[k]] += fabs(matrix->values[k] * z[j]);
  }
  for (int i = 0; i < matrix->rows; i++)
    sum += (g[i] / (1.0 + terms[i])) * (g[i] / (1.0 + terms[i]));
  return sqrt(sum);
}

static modelica_boolean scalingPlausible(const SCALING_DATA *scaled, const double *z)
{
  SCALING_WORK *work = scaled->work;
  const int n = scaled->size;
  if (!vecFinite(n, z))
    return FALSE;
  if (!work->binding.nls)
    return TRUE;
  vecScale(n, z, work->xScale, work->x);
  work->x[n] = work->binding.nls->initHomotopy ? 1.0 : work->fixedParameter;
  if (scalingPhysicalResidual(scaled, work->f))
    return FALSE;
  for (int i = 0; i < n; i++)
    if (!(fabs(work->f[i] * work->accuracy[i]) <= SCALING_SANITY_TOL))
      return FALSE;
  return TRUE;
}

modelica_boolean scalingFinalize(const SCALING_DATA *scaled, const double *z, SCALING_ACTION action)
{
  SCALING_WORK *work = scaled->work;
  double *solution = work->binding.nls ? work->binding.nls->nlsx : work->binding.solution;
  if (action == SCALING_ACCEPT && !scalingPlausible(scaled, z))
  {
    scalingRestore(scaled, solution);
    return FALSE;
  }
  vecScale(scaled->size, z, work->xScale, solution);
  if (work->binding.nls)
  {
    NONLINEAR_SYSTEM_DATA *nls = work->binding.nls;
    vecScale(scaled->size, scaled->nlsxOld, work->xScale, nls->nlsxOld);
    vecScale(scaled->size, scaled->nlsxExtrapolation, work->xScale, nls->nlsxExtrapolation);
  }
  if (action == SCALING_RETURN)
    scalingRestore(scaled, solution);
  return action == SCALING_ACCEPT;
}
