#include <klu.h>

#include "gbode_main.h"
#include "gbode_sparse.h"
#include "gbode_rosenbrock_linear.h"

struct GB_ROSENBROCK_LINEAR_DATA
{
  klu_common common;
  klu_symbolic *symbolic;
  klu_numeric *numeric;

  double *jacobian;
  double *matrix;

  int *odeToSystem;
  int *diagonalIndices;

  double *work;

  int size;
  int maxSize;

  modelica_boolean isFast;
  modelica_boolean structureDirty;
};

static inline SPARSE_PATTERN *getODEPattern(DATA *data,
                                            DATA_GBODE *gbData,
                                            GB_ROSENBROCK_LINEAR_DATA *linear)
{
  if (linear->isFast) {
    return gbData->gbfData->sparsePattern_ODE;
  }

  return data->simulationInfo ->analyticJacobians[data->callback->INDEX_JAC_A] .sparsePattern;
}

static inline SPARSE_PATTERN *getSystemPattern(DATA_GBODE *gbData,
                                               GB_ROSENBROCK_LINEAR_DATA *linear)
{
  return linear->isFast ? gbData->gbfData->sparsePattern_NLS : gbData->sparsePattern_NLS;
}

GB_ROSENBROCK_LINEAR_DATA *gbRosenbrockLinearAllocate(DATA *data,
                                                       DATA_GBODE *gbData,
                                                       modelica_boolean isFast)
{
  JACOBIAN *jacobian = &data->simulationInfo->analyticJacobians[data->callback->INDEX_JAC_A];
  GB_ROSENBROCK_LINEAR_DATA *linear = calloc(1, sizeof(GB_ROSENBROCK_LINEAR_DATA));

  linear->isFast = isFast;
  linear->structureDirty = isFast;

  linear->maxSize = gbData->nStates;
  linear->size = isFast ? 0 : gbData->nStates;

  linear->jacobian = malloc(jacobian->sparsePattern->nnz * sizeof(double));
  linear->odeToSystem = malloc(jacobian->sparsePattern->nnz * sizeof(int));
  linear->diagonalIndices = malloc(gbData->nStates * sizeof(int));
  linear->work = malloc(4 * gbData->nStates * sizeof(double));
  linear->matrix = malloc((jacobian->sparsePattern->nnz + gbData->nStates) * sizeof(double));

  klu_defaults(&linear->common);

  if (!isFast) {
    SPARSE_PATTERN *odePattern = getODEPattern(data, gbData, linear);
    SPARSE_PATTERN *systemPattern = getSystemPattern(gbData, linear);

    gbodeMapSparsePattern(odePattern, systemPattern, linear->size, linear->odeToSystem, linear->diagonalIndices);

    linear->symbolic = klu_analyze(linear->size, (int *)systemPattern->leadindex, (int *)systemPattern->index, &linear->common);

    if (!linear->symbolic || linear->common.status < 0) {
      gbRosenbrockLinearFree(linear);
      return NULL;
    }
  }

  return linear;
}

void gbRosenbrockLinearScheduleFastStatesUpdate(GB_ROSENBROCK_LINEAR_DATA *linear)
{
  assert(linear->isFast);
  linear->structureDirty = TRUE;
}

static int updateFastStructure(DATA_GBODE *gbData,
                               GB_ROSENBROCK_LINEAR_DATA *linear)
{
  SPARSE_PATTERN *odePattern = gbData->gbfData->sparsePattern_ODE;
  SPARSE_PATTERN *systemPattern = gbData->gbfData->sparsePattern_NLS;

  linear->size = gbData->nFastStates;

  gbodeMapSparsePattern(odePattern, systemPattern, linear->size, linear->odeToSystem, linear->diagonalIndices);

  if (linear->numeric) {
    klu_free_numeric(&linear->numeric, &linear->common);
  }

  if (linear->symbolic) {
    klu_free_symbolic(&linear->symbolic, &linear->common);
  }

  linear->symbolic = klu_analyze(linear->size, (int *)systemPattern->leadindex, (int *)systemPattern->index, &linear->common);

  if (!linear->symbolic || linear->common.status < 0) {
    return -1;
  }

  linear->structureDirty = FALSE;

  return 0;
}




static void ros_evalJacobianMR(DATA* data,
                                      threadData_t *threadData,
                                      DATA_GBODE *gbData,
                                      JACOBIAN* fullJac,
                                      GB_ROSENBROCK_LINEAR_DATA *linear,
                                      double* smallJac)
{
  const SPARSE_PATTERN* smallSp = gbData->gbfData->sparsePattern_ODE;

  int* fast_idx = gbData->fastStatesIdx;
  unsigned int  size_fast = gbData->nFastStates;

  fullJac->evalSelection = NULL;
  memset(fullJac->seedVars, 0, fullJac->sizeCols * sizeof(modelica_real));

  int color, col, nz;

  for (color = 0; color < smallSp->maxColors; color++)
  {
    for (col = 0; col < size_fast; col++)
    {
      unsigned int big_col = fast_idx[col];

      if (smallSp->colorCols[col] - 1 == color)
      {
        fullJac->seedVars[big_col] = 1.0;
      }
    }

    fullJac->evalColumn(data, threadData, fullJac, NULL);

    for (col = 0; col < size_fast; col++)
    {
      unsigned int big_col = fast_idx[col];

      if (smallSp->colorCols[col] - 1 == color)
      {
        for (nz = smallSp->leadindex[col]; nz < smallSp->leadindex[col + 1]; nz++)
        {
          unsigned int small_row = smallSp->index[nz];
          unsigned int full_row = fast_idx[small_row];

          smallJac[nz] = fullJac->resultVars[full_row];
        }

        fullJac->seedVars[big_col] = 0.0;
      }
    }
  }

  fullJac->evalSelection = NULL;
}

static void ros_evalNumericalJacobian(DATA *data,
                                             threadData_t *threadData,
                                             DATA_GBODE *gbData,
                                             GB_ROSENBROCK_LINEAR_DATA *linear)
{
  const double delta_h = numericalDifferentiationDeltaXsolver;

  const SPARSE_PATTERN *sparsity = getODEPattern(data, gbData, linear);
  EVAL_SELECTION *selection = NULL;
  int *state_map = NULL;
  int size = gbData->nStates;
  int full_size = gbData->nStates;

  if (linear->isFast)
  {
    state_map = gbData->fastStatesIdx;
    size = gbData->nFastStates;
    selection = gbData->gbfData->evalSelectionFast;
  }

  double *x = data->localData[0]->realVars;
  double *der_x = &data->localData[0]->realVars[full_size];

  // work 0 ... full_size - 1 is used already by the backup data
  double *der_x_ref = &linear->work[full_size];
  double *x_save = &linear->work[2 * full_size];
  double *delta_hh = &linear->work[3 * full_size];

  const double *nominals = gbData->nominals;
  const double *maxs = gbData->maxs;

  memcpy(der_x_ref, der_x, full_size * sizeof(double));

  for (unsigned int color = 0; color < sparsity->maxColors; color++)
  {
    // careful perturbation of the variables (a la DASSL interface)
    for (unsigned int col = 0; col < size; col++)
    {
      unsigned int big_col = state_map ? state_map[col] : col;

      if (sparsity->colorCols[col] - 1 == color)
      {
        // we follow the procedure of the DASSL interface for the selection of perturbation h_i

        // h * f(x)_i
        double delta_hhh = delta_h * der_x_ref[big_col];

        // scal_raw = ATOL * NOMINAL + RTOL * abs(x_i), we use the real (un-transformed) integrator tolerances though
        double raw_weight = data->simulationInfo->tolerance * nominals[big_col] + data->simulationInfo->tolerance * fabs(x[big_col]);

        // choose h_i := h * max(abs(x_i), h * f(x)_i, ATOL * NOMINAL + RTOL * abs(x_i), 1e-3)
        delta_hh[big_col] = delta_h * fmax(fmax(fmax(fabs(x[big_col]), 1e-3), fabs(delta_hhh)), fabs(raw_weight));
        delta_hh[big_col] = x[big_col] + delta_hh[big_col] - x[big_col];

        if (x[big_col] + delta_hh[big_col] >= maxs[big_col])
        {
          delta_hh[big_col] *= -1;
        }

        x_save[big_col] = x[big_col];
        x[big_col] += delta_hh[big_col];
        delta_hh[big_col] = 1.0 / delta_hh[big_col];
      }
    }

    // eval f(x + h)
    gbode_fODE(data, threadData, NULL, selection);

    // do forward finite differencing (f(x + h) - f(x)) / h and reset states
    for (unsigned int col = 0; col < size; col++)
    {
      unsigned int big_col = state_map ? state_map[col] : col;

      if (sparsity->colorCols[col] - 1 == color)
      {
        for (unsigned int nz = sparsity->leadindex[col]; nz < sparsity->leadindex[col + 1]; nz++)
        {
          unsigned int small_row = sparsity->index[nz];
          unsigned int big_row   = state_map ? state_map[small_row] : small_row;

          linear->jacobian[nz] = (der_x[big_row] - der_x_ref[big_row]) * delta_hh[big_col];
        }

        x[big_col] = x_save[big_col];
      }
    }
  }
}

static int done = 0;

/**
 * @brief Calculate ODE Jacobian (numerical or analytic) depending on availability of
 *        analytic Jacobian.
 *
 * Fills the linear->jacobian callback buffer with the ODE Jacobian.
 * It requires the sparsity pattern and a work array of size 3 * #states in linear.
 * This is just a wrapper around evalJacobian to also support numerical ODE Jacobians.
 *
 * @param data        DATA object
 * @param threadData  Thread data
 * @param gbData      GBODE solver data
 * @param linear         Internal strategy data (linear->jacobian will be filled)
 */
static int ros_evalJacobian(DATA *data, threadData_t *threadData, DATA_GBODE *gbData, GB_ROSENBROCK_LINEAR_DATA *linear)
{
  int ret = -1;
  if (done != 0) return 0;

  /* try */
#if !defined(OMC_EMCC)
  MMC_TRY_INTERNAL(simulationJumpBuffer)
#endif

  rt_tick(SIM_TIMER_JACOBIAN);
  JACOBIAN* jacobian_ODE = &(data->simulationInfo->analyticJacobians[data->callback->INDEX_JAC_A]);

  if (linear->isFast && jacobian_ODE->availability == JACOBIAN_AVAILABLE)
  {
    ros_evalJacobianMR(data, threadData, gbData, jacobian_ODE, linear, linear->jacobian);
  }
  else if (!linear->isFast && jacobian_ODE->availability == JACOBIAN_AVAILABLE)
  {
    evalJacobian(data, threadData, jacobian_ODE, NULL, linear->jacobian, FALSE);
  }
  else
  {
    ros_evalNumericalJacobian(data, threadData, gbData, linear);
  }

  ret = 0;

  #if !defined(OMC_EMCC)
    MMC_CATCH_INTERNAL(simulationJumpBuffer)
  #endif

  if (linear->isFast)
  {
    gbData->gbfData->stats.nCallsJacobian++;
  }
  else
  {
    gbData->stats.nCallsJacobian++;
  }

  rt_accumulate(SIM_TIMER_JACOBIAN);

  done = (++done % 1);

  return ret;
}

int gbRosenbrockLinearPrepare(DATA *data, threadData_t *threadData, DATA_GBODE *gbData, GB_ROSENBROCK_LINEAR_DATA *linear)
{
  if (linear->structureDirty) {
    if (updateFastStructure(gbData, linear) != 0) {
      return -1;
    }
  }

  return ros_evalJacobian(data, threadData, gbData, linear);
}

int gbRosenbrockLinearFactorize(DATA *data,
                                DATA_GBODE *gbData,
                                GB_ROSENBROCK_LINEAR_DATA *linear,
                                double diagonalWeight)
{
  SPARSE_PATTERN *odePattern = getODEPattern(data, gbData, linear);
  SPARSE_PATTERN *systemPattern = getSystemPattern(gbData, linear);

  memset(linear->matrix, 0, systemPattern->nnz * sizeof(double));

  for (unsigned int nz = 0; nz < odePattern->nnz; nz++) {
    linear->matrix[linear->odeToSystem[nz]] = -linear->jacobian[nz];
  }

  for (int i = 0; i < linear->size; i++) {
    linear->matrix[linear->diagonalIndices[i]] += diagonalWeight;
  }

  if (linear->numeric) {
    klu_refactor((int *)systemPattern->leadindex, (int *)systemPattern->index, linear->matrix, linear->symbolic, linear->numeric, &linear->common);
  } else {
    linear->numeric = klu_factor((int *)systemPattern->leadindex, (int *)systemPattern->index, linear->matrix, linear->symbolic, &linear->common);
  }

  return linear->common.status < 0 ? -1 : 0;
}

int gbRosenbrockLinearSolve(GB_ROSENBROCK_LINEAR_DATA *linear,
                            double *rhs)
{
  if (!linear->symbolic || !linear->numeric) {
    return -1;
  }

  int ret = klu_solve(linear->symbolic, linear->numeric, linear->size, 1, rhs, &linear->common);

  return ret ? 0 : -1;
}

void gbRosenbrockLinearFree(GB_ROSENBROCK_LINEAR_DATA *linear)
{
  if (!linear) {
    return;
  }

  if (linear->numeric) {
    klu_free_numeric(&linear->numeric, &linear->common);
  }

  if (linear->symbolic) {
    klu_free_symbolic(&linear->symbolic, &linear->common);
  }

  free(linear->jacobian);
  free(linear->matrix);
  free(linear->odeToSystem);
  free(linear->diagonalIndices);
  free(linear->work);

  free(linear);
}
