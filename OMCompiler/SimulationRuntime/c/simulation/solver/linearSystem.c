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

/*! \file linearSystem.c
 */

#include <math.h>
#include <string.h>

#include "model_help.h"
#include "../../util/omc_error.h"
#include "../jacobian_util.h"
#include "../arrayIndex.h"
#include "../../util/rtclock.h"
#include "nonlinearSystem.h"
#include "linearSystem.h"
#include "scaling.h"
#include "linearSolverLapack.h"
#if !defined(OMC_FMI_RUNTIME)
#include "omc_config.h"
#endif
#include "linearSolverKlu.h"
#include "linearSolverLis.h"
#include "linearSolverTotalPivot.h"
#include "../options.h"
#include "../simulation_info_json.h"

#if defined(OMC_FMI_RUNTIME)
#include "blaswrap.h"
#endif

extern void dscal_(const int *n, const double *alpha, double *x, const int *incX);

static void setAElement(int row, int col, double value, int nth, LINEAR_SYSTEM_DATA* linearSystemData, threadData_t* threadData);
static void setBElement(int row, double value, LINEAR_SYSTEM_DATA* linearSystemData, threadData_t* threadData);

int check_linear_solution(DATA *data, int printFailingSystems, int sysNumber);

/*! \fn int initializeLinearSystems(DATA *data)
 *
 *  This function allocates memory for all linear systems.
 *
 *  \param [ref] [data]
 */
int initializeLinearSystems(DATA *data, threadData_t *threadData)
{
  int i, nnz;
  int size;
  LINEAR_SYSTEM_DATA *linsys = data->simulationInfo->linearSystemData;

  infoStreamPrint(OMC_LOG_LS, 1, "initialize linear system solvers");
  infoStreamPrint(OMC_LOG_LS, 0, "%ld linear systems", data->modelData->nLinearSystems);

  if (LSS_DEFAULT == data->simulationInfo->lssMethod) {
#ifdef WITH_SUITESPARSE
    data->simulationInfo->lssMethod = LSS_KLU;
#else
    data->simulationInfo->lssMethod = LSS_LIS;
#endif
  }

  for(i=0; i<data->modelData->nLinearSystems; ++i)
  {
    size = linsys[i].size;
    nnz = linsys[i].nnz;
    linsys[i].totalTime = 0;
    linsys[i].failed = 0;

    /* allocate system data */
    linsys[i].b = (double*) malloc(size*sizeof(double));

    /* check if analytical jacobian is created */
    if (1 == linsys[i].method)
    {
      if(linsys[i].jacobianIndex != -1)
      {
        assertStreamPrint(threadData, 0 != linsys[i].analyticalJacobianColumn, "jacobian function pointer is invalid" );
      }
      JACOBIAN* jacobian = &(data->simulationInfo->analyticJacobians[linsys[i].jacobianIndex]);
      if(linsys[i].initialAnalyticalJacobian(data, threadData, jacobian))
      {
        linsys[i].jacobianIndex = -1;
        throwStreamPrint(threadData, "Failed to initialize the jacobian for torn linear system %d.", (int)linsys[i].equationIndex);
      }
      /* evalJacobian() fills sizeRows*sizeCols entries, the solvers hand it a
       * size x (size+1) buffer. A wider Jacobian would run over it. */
      if(jacobian->sizeRows != size || jacobian->sizeCols != size)
      {
        linsys[i].jacobianIndex = -1;
        throwStreamPrint(threadData, "Jacobian of torn linear system %d is %ux%u, but the system has size %d.", (int)linsys[i].equationIndex, jacobian->sizeRows, jacobian->sizeCols, size);
      }
      nnz = jacobian->sparsePattern->nnz;
      linsys[i].nnz = nnz;

      linsys[i].jacobian = jacobian;
    }

    /* -ls reaches klu too, so naming a solver can override the format. */
    if (omc_flag[FLAG_LSS]) {
      linsys[i].useSparseSolver = 1;
    } else if (omc_flag[FLAG_LS]) {
      linsys[i].useSparseSolver = 0;
    } else if (omc_flag[FLAG_LSS_MAX_DENSITY] || omc_flag[FLAG_LSS_MIN_SIZE]) {
      double density = nnz / ((double) size * (double) size);
      linsys[i].useSparseSolver = density < linearSparseSolverMaxDensity || size > linearSparseSolverMinSize;
      if (linsys[i].useSparseSolver) {
        infoStreamPrint(OMC_LOG_STDOUT, 0,
                        "Using sparse solver for linear system %d (%d),\n"
                        "because density of %.3f is under threshold of %.3f or size of %d exceeds threshold of %d.",
                        i, (int)linsys[i].equationIndex, density, linearSparseSolverMaxDensity, size, linearSparseSolverMinSize);
      }
    } else if (linsys[i].matrixFormat == OMC_MATRIX_SPARSE) {
      linsys[i].useSparseSolver = 1;
    }

    /* Allocate nominal, min and max */
    linsys[i].positiveNominal = (double*) malloc(size*sizeof(double));
    linsys[i].min = (double*) malloc(size*sizeof(double));
    linsys[i].max = (double*) malloc(size*sizeof(double));

    initializeStaticLSData(data, threadData, &linsys[i]);

    /* allocate solver data */
    /* the implementation of matrix A is solver-specific */
    if(linsys[i].useSparseSolver == 1)
    {
      switch(data->simulationInfo->lssMethod)
      {
    #ifdef WITH_SUITESPARSE
      case LSS_KLU:
        linsys[i].setAElement = setAElement;
        linsys[i].setBElement = setBElement;
        allocateKluData(size, size, nnz, linsys[i].solverData);
        break;
    #else
      case LSS_KLU:
        throwStreamPrint(threadData, "OMC is compiled without KLU.");
        break;
    #endif
      case LSS_LIS:
        linsys[i].setAElement = setAElement;
        linsys[i].setBElement = setBElement;
        allocateLisData(size, size, nnz, linsys[i].solverData);
        break;
      default:
        throwStreamPrint(threadData, "unrecognized sparse linear solver (%d)", data->simulationInfo->lssMethod);
      }
    }
    if(linsys[i].useSparseSolver == 0) /* Not an else-statement because there might not be a sparse linear solver available */
    {
      switch(data->simulationInfo->lsMethod)
      {
      case LS_LAPACK:
        linsys[i].setAElement = setAElement;
        linsys[i].setBElement = setBElement;
        allocateLapackData(size, linsys[i].solverData);
        break;

      case LS_LIS:
        linsys[i].setAElement = setAElement;
        linsys[i].setBElement = setBElement;
        allocateLisData(size, size, nnz, linsys[i].solverData);
        break;
    #ifdef WITH_SUITESPARSE
      case LS_KLU:
        linsys[i].setAElement = setAElement;
        linsys[i].setBElement = setBElement;
        allocateKluData(size, size, nnz, linsys[i].solverData);
        break;
    #endif

      case LS_TOTALPIVOT:
        linsys[i].setAElement = setAElement;
        linsys[i].setBElement = setBElement;
        allocateTotalPivotData(size, linsys[i].solverData);
        break;

      case LS_DEFAULT:
        linsys[i].setAElement = setAElement;
        linsys[i].setBElement = setBElement;
        allocateLapackData(size, linsys[i].solverData);
        allocateTotalPivotData(size, linsys[i].solverData);
        break;

      default:
        throwStreamPrint(threadData, "unrecognized dense linear solver (%d)", data->simulationInfo->lsMethod);
      }
    }
    const int method = linsys[i].useSparseSolver
      ? (data->simulationInfo->lssMethod == LSS_KLU ? LS_KLU : LS_LIS)
      : data->simulationInfo->lsMethod;
    linsys[i].matrixFormat = method == LS_KLU || method == LS_LIS ? OMC_MATRIX_SPARSE : OMC_MATRIX_DENSE;
    linsys[i].A = calloc(linsys[i].matrixFormat == OMC_MATRIX_DENSE ? (size_t)size * size : nnz, sizeof(double));
    if (linsys[i].method)
      linsys[i].sparsePattern = linsys[i].jacobian->sparsePattern;
    else if (linsys[i].matrixFormat == OMC_MATRIX_SPARSE)
      linsys[i].assemblyMap = calloc(nnz, sizeof(unsigned int));

  }

  messageClose(OMC_LOG_LS);

  return 0;
}

/**
 * @brief Set min, max, nominal for linear systems.
 *
 * This function allocates memory for sparsity pattern and
 * initialized nominal, min, max and spsarsity pattern.
 *
 * @param data          Pointer to data.
 * @param threadData    Thread data for error handling.
 * @return int          Return 0.
 */
int updateStaticDataOfLinearSystems(DATA *data, threadData_t *threadData)
{
  int i, nnz;
  int size;
  LINEAR_SYSTEM_DATA *linsys = data->simulationInfo->linearSystemData;

  infoStreamPrint(OMC_LOG_LS_V, 1, "update static data of linear system solvers");

  for(i=0; i<data->modelData->nLinearSystems; ++i)
  {
    // check if LS is initialized
    if (linsys[i].positiveNominal == NULL || linsys[i].min == NULL || linsys[i].max==NULL)
    {
      throwStreamPrint(threadData, "Static data of Linear system not initialized for linear system %i",i);
    }
    initializeStaticLSData(data, threadData, &linsys[i]);
  }

  messageClose(OMC_LOG_LS_V);

  return 0;
}

/*! \fn int printLinearSystemStatistics(DATA *data)
 *
 *  This function print memory for all linear systems.
 *
 *  \param [ref] [data]
 *         [in]  [sysNumber] index of corresponding linear System
 */
void printLinearSystemSolvingStatistics(DATA *data, int sysNumber, int logLevel)
{
  LINEAR_SYSTEM_DATA* linsys = data->simulationInfo->linearSystemData;
  infoStreamPrint(logLevel, 1, "Linear system %d with (size = %d, nonZeroElements = %d, density = %.2f %%) solver statistics:",
                               (int)linsys[sysNumber].equationIndex, (int)linsys[sysNumber].size, (int)linsys[sysNumber].nnz,
                               (((double) linsys[sysNumber].nnz) / ((double)(linsys[sysNumber].size*linsys[sysNumber].size)))*100 );
  infoStreamPrint(logLevel, 0, " number of calls                : %ld", linsys[sysNumber].numberOfCall);
  infoStreamPrint(logLevel, 0, " average time per call          : %g", linsys[sysNumber].totalTime/linsys[sysNumber].numberOfCall);
  infoStreamPrint(logLevel, 0, " time of jacobian evaluations   : %g", linsys[sysNumber].jacobianTime);
  infoStreamPrint(logLevel, 0, " total time                     : %g", linsys[sysNumber].totalTime);
  messageClose(logLevel);
}

/*! \fn freeLinearSystems
 *
 *  This function frees memory of linear systems.
 *
 *  \param [ref] [data]
 */
int freeLinearSystems(DATA *data, threadData_t *threadData)
{
  int i;
  LINEAR_SYSTEM_DATA* linsys = data->simulationInfo->linearSystemData;

  infoStreamPrint(OMC_LOG_LS_V, 1, "free linear system solvers");
  for(i=0; i<data->modelData->nLinearSystems; ++i)
  {
    scalingFree(linsys[i].scaled);
    linsys[i].scaled = NULL;
    free(linsys[i].A);
    free(linsys[i].assemblyMap);
    if (!linsys[i].method)
      freeSparsePattern(linsys[i].sparsePattern);
    /* free system and solver data */
    free(linsys[i].positiveNominal); linsys[i].positiveNominal = NULL;
    free(linsys[i].min); linsys[i].min = NULL;
    free(linsys[i].max); linsys[i].max = NULL;

    free(linsys[i].b); linsys[i].b = NULL;

    /* ToDo Implement unique function to free a JACOBIAN */
    if (1 == linsys[i].method) {
      JACOBIAN* jacobian = &(data->simulationInfo->analyticJacobians[linsys[i].jacobianIndex]);
      freeJacobian(jacobian);
      /* Note: The Jacobian of data->simulationInfo itself will be free later. */
      /* jacobian only aliases the Jacobian freed above. */
      linsys[i].jacobian = NULL;
    }

    if(linsys[i].useSparseSolver == 1)
    {
      switch(data->simulationInfo->lssMethod)
      {
      case LSS_LIS:
        freeLisData(linsys[i].solverData);
        break;

    #ifdef WITH_SUITESPARSE
      case LSS_KLU:
        freeKluData(linsys[i].solverData);
        break;
    #endif

      default:
        throwStreamPrint(threadData, "unrecognized sparse linear solver (%d)", data->simulationInfo->lssMethod);
      }
    }
    else { // useSparseSolver == 0
      switch(data->simulationInfo->lsMethod) {
      case LS_LAPACK:
        freeLapackData(linsys[i].solverData);
        break;

      case LS_LIS:
        freeLisData(linsys[i].solverData);
        break;

  #ifdef WITH_SUITESPARSE
      case LS_KLU:
        freeKluData(linsys[i].solverData);
        break;
  #endif

      case LS_TOTALPIVOT:
        freeTotalPivotData(linsys[i].solverData);
        break;

      case LS_DEFAULT:
        freeLapackData(linsys[i].solverData);
        freeTotalPivotData(linsys[i].solverData);
        break;

      default:
        throwStreamPrint(threadData, "unrecognized dense linear solver (%d)", data->simulationInfo->lsMethod);
      }
    }
  }

  messageClose(OMC_LOG_LS_V);

  return 0;
}

/*! \fn solve linear system
 *
 *  \param  [ref]     data
 *          [ref]     threadData
 *          [in]      sysNumber   index of corresponding linear System
 *          [in/out]  aux_x       Auxiliary vector with values for x. Contains solution on output.
 */
static void finishLinearPattern(LINEAR_SYSTEM_DATA *system)
{
  SPARSE_PAIRS *pairs = &system->assembly;
  const int nnz = pairs->size;
  unsigned int *next = calloc(system->size + 1, sizeof(unsigned int));
  unsigned int *map = malloc(nnz * sizeof(unsigned int));
  double *values = malloc(nnz * sizeof(double));
  for (int k = 0; k < nnz; k++)
    next[pairs->cols[k] + 1]++;
  for (int j = 1; j <= system->size; j++)
    next[j] += next[j - 1];
  for (int k = 0; k < nnz; k++)
  {
    map[k] = next[pairs->cols[k]]++;
    values[map[k]] = system->A[k];
  }
  for (int k = 0; k < system->nnz; k++)
    system->assemblyMap[k] = map[system->assemblyMap[k]];
  system->sparsePattern = sparsePatternFromPairs(pairs, system->size);
  free(system->A);
  system->A = values;
  free(next);
  free(map);
}

static void assembleLinearSystem(DATA *data, threadData_t *threadData,
                                  LINEAR_SYSTEM_DATA *system, double *x, modelica_boolean reuse)
{
  const int n = system->size;
  RESIDUAL_USERDATA userData = {data, threadData, NULL};
  int flag = 1;
  if (system->method)
  {
    system->residualFunc(&userData, x, system->b, &flag);
    if (!reuse)
    {
      evalJacobian(data, threadData, system->jacobian, system->parentJacobian,
                   system->A, system->matrixFormat == OMC_MATRIX_DENSE);
      const int entries = system->matrixFormat == OMC_MATRIX_DENSE ? n * n : system->nnz;
      const int increment = 1;
      const double minusOne = -1.0;
      dscal_(&entries, &minusOne, system->A, &increment);
    }
  }
  else
  {
    if (!reuse)
    {
      /* setA writes every entry of a known sparse pattern */
      if (system->matrixFormat == OMC_MATRIX_DENSE || !system->sparsePattern)
        memset(system->A, 0, (system->matrixFormat == OMC_MATRIX_DENSE ? (size_t)n * n : system->nnz) * sizeof(double));
      system->setA(data, threadData, system);
      if (system->matrixFormat == OMC_MATRIX_SPARSE && !system->sparsePattern)
        finishLinearPattern(system);
    }
    system->setb(data, threadData, system);
  }
}

static int validateLinearResult(const SCALING_DATA *scaled, int success)
{
  if (!success || success == 2)
    return success;
  if (scalingFinalize(scaled, scaled->nlsx, SCALING_ACCEPT))
    return 1;
  infoStreamPrint(OMC_LOG_LS_V, 0, "Linear solution rejected: it is not finite.");
  return 0;
}

static int solveLinearAttempt(DATA *data, threadData_t *threadData, int sysNumber, const SCALING_DATA *scaled)
{
  LINEAR_SYSTEM_DATA *linsys = &data->simulationInfo->linearSystemData[sysNumber];
  double *aux_x = scaled->nlsx;
  int success;
  int logLevel;
  if(linsys->useSparseSolver == 1)
  {
    switch(data->simulationInfo->lssMethod)
    {
    case LSS_LIS:
      success = solveLis(data, threadData, sysNumber, aux_x, scaled);
      break;
  #ifdef WITH_SUITESPARSE
    case LSS_KLU:
      success = solveKlu(data, threadData, sysNumber, aux_x, scaled);
      break;
  #else
    case LSS_KLU:
      throwStreamPrint(threadData, "OMC is compiled without KLU.");
      break;
  #endif
    default:
      throwStreamPrint(threadData, "unrecognized sparse linear solver (%d)", data->simulationInfo->lssMethod);
    }
  }

  else{
    switch(data->simulationInfo->lsMethod)
    {
    case LS_LAPACK:
      success = solveLapack(data, threadData, sysNumber, aux_x, scaled);
      break;

    case LS_LIS:
      success = solveLis(data, threadData, sysNumber, aux_x, scaled);
      break;
  #ifdef WITH_SUITESPARSE
    case LS_KLU:
      success = solveKlu(data, threadData, sysNumber, aux_x, scaled);
      break;
  #endif

    case LS_TOTALPIVOT:
      success = solveTotalPivot(data, threadData, sysNumber, aux_x, scaled);
      break;

    case LS_DEFAULT:
      success = solveLapack(data, threadData, sysNumber, aux_x, scaled);
      success = validateLinearResult(scaled, success);
      if (success)
      {
        linsys->failed = 0;
        return success;
      }
      memcpy(aux_x, scaled->nlsxOld, scaled->size * sizeof(double));

      /* check if solution process was successful, if not use alternative tearing set if available (dynamic tearing)*/
      if (!success && linsys->strictTearingFunctionCall != NULL){
        debugString(OMC_LOG_DT, "Solving the casual tearing set failed! Now the strict tearing set is used.");
        success = linsys->strictTearingFunctionCall(data, threadData);
        if (success){
          success=2;
          linsys->failed = 0;
        }
        else {
          linsys->failed = 1;
        }
      }
      else{
      /* if there is no alternative tearing set, use fallback solver */
      if (!success){
        if (linsys->failed){
          logLevel = OMC_LOG_LS;
        } else {
          logLevel = OMC_LOG_STDOUT;
        }
        warningStreamPrintWithLimit(logLevel, 0, linsys->numberOfFailures, data->simulationInfo->maxWarnDisplays,
                                    "The default linear solver fails, the fallback solver with total pivoting is started at time %f. That might raise performance issues, for more information use -lv LOG_LS.", data->localData[0]->timeValue);
        success = solveTotalPivot(data, threadData, sysNumber, aux_x, scaled);
        linsys->failed = 1;
      } else {
        linsys->failed = 0;
      }
      }
      break;

    default:
      throwStreamPrint(threadData, "unrecognized dense linear solver (%d)", data->simulationInfo->lsMethod);
    }
  }
  return validateLinearResult(scaled, success);
}

int solve_linear_system(DATA *data, threadData_t *threadData, int sysNumber, double* aux_x)
{
  int retVal;
  int success;
  LINEAR_SYSTEM_DATA* linsys = &(data->simulationInfo->linearSystemData[sysNumber]);

  if (!linsys->logActive) {
    deactivateLogging();
  }

  rt_ext_tp_tick(&(linsys->totalTimeClock));

  /* enable to avoid division by zero */
  data->simulationInfo->noThrowDivZero = 1;

  const int reuse = data->simulationInfo->currentContext == CONTEXT_SYM_JACOBIAN && data->simulationInfo->currentJacobianEval > 0;
  assembleLinearSystem(data, threadData, linsys, aux_x, reuse);
  const SCALING_BINDING binding = {.userData = {data, threadData, NULL}, .ls = linsys,
    .solution = aux_x, .size = linsys->size};
  const SCALING_BINDING *initial = &binding;
  success = 0;
  while (1)
  {
    const SCALING_STATE state = scalingPrepare(&linsys->scaled, initial);
    initial = NULL;
    if (state == SCALING_EXHAUSTED)
      break;
    if (state == SCALING_FAILED)
      continue;
    success = solveLinearAttempt(data, threadData, sysNumber, linsys->scaled);
    if (success)
      break;
  }
  linsys->solved = success;

  linsys->totalTime += rt_ext_tp_tock(&(linsys->totalTimeClock));
  linsys->numberOfCall++;

  retVal = check_linear_solution(data, 1, sysNumber);

  if (!linsys->logActive) {
    reactivateLogging();
  }

  return retVal;
}

/*! \fn check_linear_solutions
 *
 *   This function check whether some of linear systems
 *   are failed to solve. If one is failed it returns 1 otherwise 0.
 *
 *  \param [in]  [data]
 *  \param [in]  [printFailingSystems]
 *  \param [out] [returnValue] It returns >0 if fail otherwise 0.
 *
 *  \author wbraun
 */
int check_linear_solutions(DATA *data, int printFailingSystems)
{
  long i;

  for(i=0; i<data->modelData->nLinearSystems; ++i)
  {
    if(check_linear_solution(data, printFailingSystems, i))
    {
      return 1;
    }
  }

  return 0;
}

/*! \fn check_linear_solution
 *   This function check whether some of linear systems
 *   are failed to solve. If one is failed it returns 1 otherwise 0.
 *
 *  \param [in]  [data]
 *  \param [in]  [printFailingSystems]
 *  \param [in]  [sysNumber] index of corresponding linear System
 *  \param [out] [returnValue] It returns 1 if fail otherwise 0.
 *
 *  \author wbraun
 */
int check_linear_solution(DATA *data, int printFailingSystems, int sysNumber)
{
  LINEAR_SYSTEM_DATA* linsys = data->simulationInfo->linearSystemData;
  long j, i = sysNumber;

  const size_t buff_size = 2048;
  char *start_buffer;
  char *nominal_buffer;

  if(linsys[i].solved == 0)
  {
    int index = linsys[i].equationIndex, indexes[2] = {1,index};
    if (!printFailingSystems)
    {
      return 1;
    }
    warningStreamPrintWithEquationIndexes(OMC_LOG_STDOUT, omc_dummyFileInfo, 1, indexes, "Solving linear system %d fails at time %g. For more information use -lv LOG_LS.", index, data->localData[0]->timeValue);

    start_buffer = (char*) malloc(buff_size * sizeof(char));
    assertStreamPrint(NULL, start_buffer != NULL, "Out of memory.");
    nominal_buffer = (char*) malloc(buff_size * sizeof(char));
    assertStreamPrint(NULL, nominal_buffer != NULL, "Out of memory.");

    for(j=0; j<modelInfoGetEquation(&data->modelData->modelDataXml, (linsys[i]).equationIndex).numVar; ++j)
    {
      int done=0;
      long k;
      const MODEL_DATA *mData = data->modelData;
      for(k=0; k<mData->nVariablesRealArray && !done; ++k)
      {
        if (!strcmp(mData->realVarsData[k].info.name, modelInfoGetEquationVar(&data->modelData->modelDataXml, (linsys[i]).equationIndex, j)))
        {
        done = 1;
        real_vector_to_string(&mData->realVarsData[k].attribute.start, mData->realVarsData[k].dimension.numberOfDimensions == 0, start_buffer, buff_size);
        real_vector_to_string(&mData->realVarsData[k].attribute.positiveNominal, mData->realVarsData[k].dimension.numberOfDimensions == 0, nominal_buffer, buff_size);
        warningStreamPrint(OMC_LOG_LS, 0, "[%ld] Real %s(start=%s, nominal=%s)",
                           j+1,
                           mData->realVarsData[k].info.name,
                           start_buffer,
                           nominal_buffer);
        }
      }
      if (!done)
      {
        warningStreamPrint(OMC_LOG_LS, 0, "[%ld] Real %s(start=?, nominal=?)", j+1, modelInfoGetEquationVar(&data->modelData->modelDataXml, (linsys[i]).equationIndex, j));
      }
    }
    messageCloseWarning(OMC_LOG_STDOUT);
    free(start_buffer);
    free(nominal_buffer);

    return 1;
  }

  if(linsys[i].solved == 2)
  {
    linsys[i].solved = 1;
    return 2;
  }

  return 0;
}

/*! \fn setAElement
 *  This function sets the (col, row)-value of linsys->A.
 *
 *  \param [in]  [row]
 *  \param [in]  [col]
 *  \param [in]  [value]
 *  \param [in]  [nth] number element in matrix,
 *                     is ignored here, used only for sparse
 *  \param [ref] [data]
 *
 */
static void setAElement(int row, int col, double value, int nth, LINEAR_SYSTEM_DATA* system, threadData_t* threadData)
{
  if (system->matrixFormat == OMC_MATRIX_DENSE)
    system->A[row + col * system->size] = value;
  else if (system->sparsePattern)
    system->A[system->assemblyMap[nth]] = value;
  else
  {
    system->assemblyMap[nth] = system->assembly.size;
    system->A[system->assembly.size] = value;
    addSparsePair(&system->assembly, col, row);
  }
}

static void setBElement(int row, double value, LINEAR_SYSTEM_DATA* system, threadData_t *threadData)
{
  system->b[row] = value;
}
