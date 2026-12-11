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

/*! \file kinsolSolver.c
 */

#include "kinsolSolver.h"

#include "nonlinearSystem.h"
#if !defined(OMC_FMI_RUNTIME)
#include "omc_config.h"
#endif
#include "omc_math.h"
#include "scaling.h"
#include "../options.h"
#include "../simulation_info_json.h"
#include "../jacobian_util.h"
#include "sundials_util.h"
#include "util/omc_error.h"

#include "events.h"
#include "model_help.h"
#include "openmodelica.h"
#include "openmodelica_func.h"
#include "util/read_matlab4.h"
#include "util/varinfo.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern double dasum_(const int *n, const double *x, const int *incX);

/* Function prototypes */
static int nlsKinsolResiduals(N_Vector x, N_Vector f, void* userData);
static int nlsSharedJac(N_Vector x, N_Vector f, SUNMatrix matrix,
                        void *context, N_Vector tmp1, N_Vector tmp2);

/**
 * @brief Set KINSOL configuration.
 *
 * @param kinsolData    Kinsol data with configuration settings.
 */
static void nlsKinsolConfigSetup(NLS_KINSOL_DATA *kinsolData) {
  /* Variables */
  int flag;

  flag = KINSetNumMaxIters(kinsolData->kinsolMemory,
                           100 * kinsolData->size); /* Set max. number of nonlinear iterations */
  checkReturnFlag_SUNDIALS(flag, SUNDIALS_KIN_FLAG, "KINSetNumMaxIters");

  kinsolData->kinsolStrategy = KIN_LINESEARCH; /* Newton with globalization strategy to solve nonlinear systems */

  flag = KINSetNoInitSetup(kinsolData->kinsolMemory, SUNFALSE); /* TODO: This is the default value. Is there a point in calling this function? */
  checkReturnFlag_SUNDIALS(flag, SUNDIALS_KIN_FLAG, "KINSetNoInitSetup");

  kinsolData->retries = 0;
  kinsolData->countResCalls = 0;
}

/**
 * @brief Initialize KINSOL data.
 *
 * Allocate memory for KINSOL data and Jacobian.
 *
 * @param kinsolData          KINSOL data.
 */
static void initKinsolMemory(NLS_KINSOL_DATA *kinsolData, const SPARSE_PATTERN *sparsePattern) {
  int flag;
  int size = kinsolData->size;

  /* Free KINSOL memory block */
  if (kinsolData->kinsolMemory != NULL || kinsolData->J != NULL) {
    errorStreamPrint(OMC_LOG_STDOUT, 0,
                     "KINSOL: Already allocated kinsol memory. Loosing memory!");
  }

  /* Create KINSOL memory block. The SUNDIALS context was created by
   * nlsKinsolAllocate, which has to happen before any SUNDIALS object. */
  kinsolData->kinsolMemory = KINCreate(kinsolData->sunctx);
  if (kinsolData->kinsolMemory == NULL) {
    errorStreamPrint(OMC_LOG_STDOUT, 0,
                     "KINSOL: In function KINCreate: An error occurred.");
  }

  flag = KINSetUserData(kinsolData->kinsolMemory, (void*)kinsolData->userData);
  checkReturnFlag_SUNDIALS(flag, SUNDIALS_KIN_FLAG, "KINSetUserData");

  /* Initialize KINSOL object */
  flag = KINInit(kinsolData->kinsolMemory, nlsKinsolResiduals,
                 kinsolData->initialGuess);
  checkReturnFlag_SUNDIALS(flag, SUNDIALS_KIN_FLAG, "KINInit");

  /* Create matrix object */
  if (kinsolData->linearSolverMethod == NLS_LS_DEFAULT ||
      kinsolData->linearSolverMethod == NLS_LS_LAPACK) {
    kinsolData->J = SUNDenseMatrix(size, size, kinsolData->sunctx);
  } else if (kinsolData->linearSolverMethod == NLS_LS_KLU) {
    assertStreamPrint(NULL, sparsePattern != NULL, "KINSOL/KLU requires a sparsity pattern.");
    kinsolData->nnz = sparsePattern->nnz;
    kinsolData->J = SUNSparseMatrix(size, size, kinsolData->nnz, SUN_CSC_MAT, kinsolData->sunctx);
  }

  /* Create linear solver object */
  if (kinsolData->linearSolverMethod == NLS_LS_DEFAULT ||
      kinsolData->linearSolverMethod == NLS_LS_TOTALPIVOT) {
    kinsolData->linSol = SUNLinSol_Dense(kinsolData->initialGuess, kinsolData->J, kinsolData->sunctx);
    if (kinsolData->linSol == NULL) {
      throwStreamPrint(NULL, "KINSOL: In function SUNLinSol_Dense: Input incompatible.");
    }
  } else if (kinsolData->linearSolverMethod == NLS_LS_LAPACK) {
    kinsolData->linSol = SUNLinSol_LapackDense(kinsolData->initialGuess, kinsolData->J, kinsolData->sunctx);
    if (kinsolData->linSol == NULL) {
      throwStreamPrint(NULL, "KINSOL: In function SUNLinSol_LapackDense: Input incompatible.");
    }
  } else if (kinsolData->linearSolverMethod == NLS_LS_KLU) {
    kinsolData->linSol = SUNLinSol_KLU(kinsolData->initialGuess, kinsolData->J, kinsolData->sunctx);
    if (kinsolData->linSol == NULL) {
      throwStreamPrint(NULL, "KINSOL: In function SUNLinSol_KLU: Input incompatible.");
    }
  } else {
    throwStreamPrint(NULL, "KINSOL: Unknown linear solver method.");
  }
  /* Log used solver */
  infoStreamPrint(OMC_LOG_NLS, 0, "KINSOL: Using linear solver method %s", NLS_LS_METHOD_NAME[kinsolData->linearSolverMethod]);

  /* Set linear solver */
  flag = KINSetLinearSolver(kinsolData->kinsolMemory, kinsolData->linSol,
                            kinsolData->J);
  checkReturnFlag_SUNDIALS(flag, SUNDIALS_KINLS_FLAG, "KINSetLinearSolver");

  flag = KINSetJacFn(kinsolData->kinsolMemory, nlsSharedJac);
  checkReturnFlag_SUNDIALS(flag, SUNDIALS_KINLS_FLAG, "KINSetJacFn");

  /* Configuration */
  nlsKinsolConfigSetup(kinsolData);
}

/**
 * @brief Error handler function given to KINSOL.
 *
 * @param errorCode   Error code from KINSOL
 * @param module      Name of the KINSOL module reporting the error.
 * @param function    Name of the function in which the error occurred.
 * @param msg         Error Message.
 * @param userData    Pointer to user data given with KINSetUserData.
 */
static void kinsolErrorHandlerFunction(int line, const char *func, const char *file,
                                const char *msg, SUNErrCode err_code,
                                void *err_user_data, SUNContext sunctx) {
  /* Variables */
  NLS_KINSOL_DATA* kinsolData;
  DATA* data;
  NONLINEAR_SYSTEM_DATA* nlsData;
  long eqSystemNumber = -1;

  (void) sunctx;

  if (err_user_data != NULL) {
    kinsolData = (NLS_KINSOL_DATA *)err_user_data;
    data = kinsolData->userData->data;
    nlsData = kinsolData->userData->nlsData;
    if (nlsData) {
      eqSystemNumber = nlsData->equationIndex;
    }
  }

  if (OMC_ACTIVE_STREAM(OMC_LOG_NLS)) {
    if (err_user_data != NULL && eqSystemNumber > 0) {
      warningStreamPrint(
          OMC_LOG_NLS, 1, "kinsol failed for system %d",
          modelInfoGetEquation(&data->modelData->modelDataXml, eqSystemNumber).id);
    } else {
      warningStreamPrint(
          OMC_LOG_NLS, 1, "kinsol failed");
    }

    warningStreamPrint(OMC_LOG_NLS, 0,
                       "[function] %s | [at] %s:%d | [error_code] %d",
                       func, file, line, err_code);
    /* Package level codes (KIN_* and friends) are not SUNErrCodes, so
     * SUNGetErrMsg() only makes sense when SUNDIALS did not supply a message. */
    warningStreamPrint(OMC_LOG_NLS, 0, "%s", msg ? msg : SUNGetErrMsg(err_code));

    messageCloseWarning(OMC_LOG_NLS);
  }
}

/**
 * @brief Allocate memory for kinsol solver data and initialize KINSOL solver.
 *
 * @param size                  Size of non-linear problem.
 * @param userData              Pointer to set NLS user data.
 * @param attemptRetry          True if KINSOL should retry with different settings after solution failed.
 * @param isPatternAvailable    True if sparsity pattern of Jacobian is available. Allocate work vectors for KLU in that case.
 * @return NLS_KINSOL_DATA*     Pointer to allocated KINSOL data.
 */
NLS_KINSOL_DATA* nlsKinsolAllocate(int size, NLS_USERDATA* userData, modelica_boolean attemptRetry, const SPARSE_PATTERN *sparsePattern) {
  /* Allocate system data */
  NLS_KINSOL_DATA *kinsolData = (NLS_KINSOL_DATA *)calloc(1, sizeof(NLS_KINSOL_DATA));

  kinsolData->size = size;
  kinsolData->linearSolverMethod = userData->nlsData->nlsLinearSolver;
  kinsolData->solved = NLS_FAILED;
  kinsolData->userData = userData;

  if (SUNContext_Create(SUN_COMM_NULL, &kinsolData->sunctx) != SUN_SUCCESS) {
    throwStreamPrint(NULL, "KINSOL: In function SUNContext_Create: An error occurred.");
  }
  sundialsSilenceLogger(kinsolData->sunctx);

  /* Set error handler */
  if (SUNContext_PushErrHandler(kinsolData->sunctx, kinsolErrorHandlerFunction, kinsolData) != SUN_SUCCESS) {
    throwStreamPrint(NULL, "KINSOL: In function SUNContext_PushErrHandler: An error occurred.");
  }


  kinsolData->maxstepfactor = maxStepFactor; /* step tolerance */
  kinsolData->numericalJacobian = FALSE;
  kinsolData->attemptRetry = attemptRetry;

  kinsolData->initialGuess = N_VNew_Serial(size, kinsolData->sunctx);
  kinsolData->ones = N_VNew_Serial(size, kinsolData->sunctx);
  kinsolData->constraints = N_VNew_Serial(size, kinsolData->sunctx);
  N_VConst(1.0, kinsolData->ones);

  kinsolData->J = NULL;

  kinsolData->kinsolMemory = NULL;

  initKinsolMemory(kinsolData, sparsePattern);

  return kinsolData;
}

/**
 * @brief Deallocates memory for KINSOL solver.
 *
 * Free memory that was allocated with `nlsKinsolAllocate`.
 *
 * @param kinsolData    Pointer to KINSOL data.
 */
void nlsKinsolFree(NLS_KINSOL_DATA* kinsolData) {
  KINFree((void *)&kinsolData->kinsolMemory);

  N_VDestroy_Serial(kinsolData->initialGuess);
  N_VDestroy_Serial(kinsolData->ones);
  N_VDestroy_Serial(kinsolData->constraints);

  /* Free linear solver data */
  SUNLinSolFree(kinsolData->linSol);
  SUNMatDestroy(kinsolData->J);

  /* The context has to outlive every SUNDIALS object created with it */
  SUNContext_Free(&kinsolData->sunctx);

  freeNlsUserData(kinsolData->userData);
  free(kinsolData);

  return;
}

/**
 * @brief Residual function for non-linear problem.
 *
 * @param x         The current value of the variable vector.
 * @param f         Output vector.
 * @param userData  Pointer to Kinsol user data.
 * @return int      Return 0 on success, return 1 on recoverable error.
 */
static int nlsKinsolResiduals(N_Vector x, N_Vector f, void* userData) {
  double *xdata = NV_DATA_S(x);
  double *fdata = NV_DATA_S(f);

  NLS_USERDATA* kinsolUserData = (NLS_USERDATA*)userData;
  DATA* data = kinsolUserData->data;
  threadData_t* threadData = kinsolUserData->threadData;
  NONLINEAR_SYSTEM_DATA* nlsData = kinsolUserData->nlsData;
  NLS_KINSOL_DATA* kinsolData = (NLS_KINSOL_DATA*)nlsData->solverData;
  RESIDUAL_USERDATA resUserData = {.data=data, .threadData=threadData, .solverData=kinsolUserData->solverData};
  int iflag = 1 /* recoverable error */;

  /* Update statistics */
  kinsolData->countResCalls++;

  OMC_TRY_INTERNAL(simulationJumpBuffer)

  /* call residual function */
  iflag = scalingResidual(nlsData->scaled, xdata, fdata);
  if (OMC_ERROR_RAISED()) { OMC_ERROR_CLEAR(); iflag = 1; }

  OMC_CATCH_INTERNAL(simulationJumpBuffer)

  return iflag;
}

static int nlsSharedJac(N_Vector x, N_Vector f, SUNMatrix matrix,
                        void *context, N_Vector tmp1, N_Vector tmp2)
{
  NLS_USERDATA *userData = context;
  NLS_KINSOL_DATA *kinsolData = userData->nlsData->solverData;
  const SCALING_DATA *scaled = userData->nlsData->scaled;
  SYSTEM_MATRIX jacobian = {.format = OMC_MATRIX_DENSE, .rows = scaled->size,
    .columns = scaled->size, .leadingDimension = scaled->size};
  if (SUNMatGetID(matrix) == SUNMATRIX_SPARSE)
  {
    const SPARSE_PATTERN *pattern = scaled->sparsePattern;
    jacobian.format = OMC_MATRIX_SPARSE;
    jacobian.pattern = pattern;
    jacobian.values = SM_DATA_S(matrix);
    for (int j = 0; j <= scaled->size; j++)
      SM_INDEXPTRS_S(matrix)[j] = pattern->leadindex[j];
    for (unsigned int k = 0; k < pattern->leadindex[scaled->size]; k++)
      SM_INDEXVALS_S(matrix)[k] = pattern->index[k];
  }
  else
    jacobian.values = SM_DATA_D(matrix);
  const int status = scalingJacobian(scaled, NV_DATA_S(x), &jacobian, kinsolData->numericalJacobian);
  if (!status && OMC_ACTIVE_STREAM(OMC_LOG_NLS_JAC))
  {
    const modelica_boolean sparse = jacobian.format == OMC_MATRIX_SPARSE;
    infoStreamPrint(OMC_LOG_NLS_JAC, 1, sparse ? "KINSOL: Sparse matrix." : "KINSOL: Dense matrix.");
    if (sparse)
      SUNSparseMatrix_Print(matrix, stdout);
    else
      SUNDenseMatrix_Print(matrix, stdout);
    for (int j = 0; j < scaled->size; j++)
    {
      const int begin = sparse ? jacobian.pattern->leadindex[j] : j * jacobian.leadingDimension;
      const int length = sparse ? jacobian.pattern->leadindex[j + 1] - begin : jacobian.rows;
#if defined(OMC_FMI_RUNTIME)
      double sum = 0.0;
      for (int k = 0; k < length; k++)
        sum += fabs(jacobian.values[begin + k]);
#else
      const int increment = 1;
      const double sum = dasum_(&length, jacobian.values + begin, &increment);
#endif
      if (sum == 0.0)
        warningStreamPrint(OMC_LOG_NLS_V, 0, "KINSOL: Column %d of Jacobian is zero. Jacobian is singular.", j);
      else
        infoStreamPrint(OMC_LOG_NLS_JAC, 0, "Column %d of Jacobian absolute sum = %g", j, sum);
    }
    messageClose(OMC_LOG_NLS_JAC);
  }
  return status;
}

/**
 * @brief Set maximum Newton step length in the shared scaled coordinates.
 *
 * @param kinsolData
 * @param maxstepfactor
 */
static void nlsKinsolSetMaxNewtonStep(NLS_KINSOL_DATA *kinsolData,
                                      double maxstepfactor) {
  /* Variables */
  int flag;

  kinsolData->mxnstepin = maxstepfactor * kinsolData->userData->nlsData->scaled->xInverseNorm;

  /* Set maximum step size */
  flag = KINSetMaxNewtonStep(kinsolData->kinsolMemory, kinsolData->mxnstepin);
  checkReturnFlag_SUNDIALS(flag, SUNDIALS_KIN_FLAG, "KINSetMaxNewtonStep");
}

/**
 * @brief Set initial guess for KINSOL
 *
 * Depending on mode extrapolate start value or use old value for
 * initialization.
 *
 * @param data
 * @param kinsolData
 * @param nlsData
 * @param mode          Has to be `INITIAL_EXTRAPOLATION` for extrapolation or
 * `INITIAL_OLDVALUES` for using old values.
 */
static void nlsKinsolResetInitial(DATA *data, NLS_KINSOL_DATA *kinsolData,
                                  NONLINEAR_SYSTEM_DATA *nlsData,
                                  initialMode mode) {
  double *xStart = NV_DATA_S(kinsolData->initialGuess);

  /* Set x vector */
  switch (mode) {
  case INITIAL_EXTRAPOLATION:
    if (data->simulationInfo->discreteCall) {
      memcpy(xStart, nlsData->scaled->nlsx, nlsData->size * (sizeof(double)));
    } else {
      memcpy(xStart, nlsData->scaled->nlsxExtrapolation,
             nlsData->size * (sizeof(double)));
    }
    break;
  case INITIAL_OLDVALUES:
    memcpy(xStart, nlsData->scaled->nlsxOld, nlsData->size * (sizeof(double)));
    break;
  default:
    errorStreamPrint(OMC_LOG_STDOUT, 0,
                     "KINSOL: Function nlsKinsolResetInitial: Unknown mode %d.",
                     (int)mode);
  }
}

/**
 * @brief Print KINSOL configuration.
 *
 * Only prints if stream `LOG_NLS_V` is active.
 *
 * @param kinsolData
 * @param nlsData
 */
static void nlsKinsolConfigPrint(NLS_KINSOL_DATA *kinsolData,
                                 NONLINEAR_SYSTEM_DATA *nlsData) {
  int retValue;
  double fNorm;
  DATA *data = kinsolData->userData->data;
  int eqSystemNumber = nlsData->equationIndex;
  _omc_vector vecStart;

  if (!omc_useStream[OMC_LOG_NLS_V]) {
    return;
  }

  _omc_initVector(&vecStart, kinsolData->size,
                  NV_DATA_S(kinsolData->initialGuess));

  if (eqSystemNumber>0) {
    _omc_printVectorWithEquationInfo(
      &vecStart, "Initial guess values", OMC_LOG_NLS_V,
      modelInfoGetEquation(&data->modelData->modelDataXml, eqSystemNumber));
  }

  infoStreamPrint(OMC_LOG_NLS_V, 0, "KINSOL F tolerance: %g", kinsolData->userData->nlsData->scaled->ftol);
  infoStreamPrint(OMC_LOG_NLS_V, 0, "KINSOL minimal step size %g",
                  kinsolData->userData->nlsData->scaled->xtol);
  infoStreamPrint(OMC_LOG_NLS_V, 0, "KINSOL max iterations %d",
                  20 * kinsolData->size);
  infoStreamPrint(OMC_LOG_NLS_V, 0, "KINSOL strategy %d",
                  kinsolData->kinsolStrategy);
  infoStreamPrint(OMC_LOG_NLS_V, 0, "KINSOL current retry %d", kinsolData->retries);
  infoStreamPrint(OMC_LOG_NLS_V, 0, "KINSOL max step %g", kinsolData->mxnstepin);
  infoStreamPrint(OMC_LOG_NLS_V, 0, "KINSOL linear solver %d",
                  kinsolData->linearSolverMethod);
}

/**
 * @brief Try to handle errors of KINSol().
 *
 * @param errorCode           Error code from KINSOL.
 * @param data                Pointer to data struct.
 * @param nlsData             Non-linear solver data.
 * @param kinsolData          Kinsol data.
 * @return modelica_boolean   Return true, if it is possible to retry KINSol().
 */
static modelica_boolean nlsKinsolErrorHandler(int errorCode, DATA *data,
                                              NONLINEAR_SYSTEM_DATA *nlsData,
                                              NLS_KINSOL_DATA *kinsolData) {
  int flag;             /* KIN_* and KINLS_* codes, which are plain macros */
  SUNErrCode sunFlag;   /* SUNLinearSolver codes, which are not */
  double fNorm;
  double *xStart = NV_DATA_S(kinsolData->initialGuess);
  long outL;

  flag = KINSetNoInitSetup(kinsolData->kinsolMemory, SUNFALSE);
  checkReturnFlag_SUNDIALS(flag, SUNDIALS_KIN_FLAG, "KINSetNoInitSetup");

  switch (errorCode) {
  case KIN_MEM_NULL:
    throwStreamPrint(NULL, "KINSOL: Memory NULL ERROR %d\n", errorCode);
    return FALSE;
    break;
  case KIN_ILL_INPUT:
    throwStreamPrint(NULL, "KINSOL: Ill input ERROR %d\n", errorCode);
    return FALSE;
    break;
  case KIN_NO_MALLOC:
    throwStreamPrint(NULL, "KINSOL: Memory issue ERROR %d\n", errorCode);
    return FALSE;
    break;
  /* Just retry with new initial guess */
  case KIN_MXNEWT_5X_EXCEEDED:
    warningStreamPrint(
        OMC_LOG_NLS_V, 0,
        "Newton step exceed the maximum step size several times. Try again "
        "after increasing maximum step size.\n");
    kinsolData->maxstepfactor *= 1e5;
    nlsKinsolSetMaxNewtonStep(kinsolData, kinsolData->maxstepfactor);
    return TRUE;
    break;
  /* Just retry without line search */
  case KIN_LINESEARCH_NONCONV:
    warningStreamPrint(
        OMC_LOG_NLS_V, 0,
        "kinsols line search did not convergence. Try without.\n");
    kinsolData->kinsolStrategy = KIN_NONE;
    kinsolData->retries--;
    return TRUE;
    break;
  /* Maybe happened because of an out-dated factorization, so just retry */
  case KIN_LSOLVE_FAIL:
    warningStreamPrint(OMC_LOG_NLS_V, 0,
                       "KINSOL: Matrix need new factorization. Try again.\n");
    if (kinsolData->linearSolverMethod == NLS_LS_KLU &&
        nlsData->scaled->sparsePattern) {
      /* Complete symbolic and numeric factorizations */
      sunFlag = SUNLinSol_KLUReInit(kinsolData->linSol, kinsolData->J,
                                    kinsolData->nnz, SUNKLU_REINIT_PARTIAL);
      checkReturnFlag_SUNDIALS(sunFlag, SUNDIALS_SUNLS_FLAG, "SUNLinSol_KLUReInit");
      return TRUE;
    }
    break;
  case KIN_MAXITER_REACHED:
  case KIN_REPTD_SYSFUNC_ERR:
    warningStreamPrint(OMC_LOG_NLS_V, 0,
                       "KINSOL: Runs into issues retry with different configuration.\n");
    break;
  case KIN_LINIT_FAIL:
    errorStreamPrint(OMC_LOG_STDOUT, 0,
                     "KINSOL: The linear solver's initialization function failed.\n");
    return errorCode;
  case KIN_LSETUP_FAIL:
    /* In case something goes wrong with the symbolic jacobian try the numerical */
    warningStreamPrint(OMC_LOG_NLS_V, 0,
                       "KINSOL: The kinls setup routine (lsetup) encountered an error. "
                       "Retry with numerical Jacobian.\n");
    if (!kinsolData->numericalJacobian && kinsolData->userData->analyticJacobian != NULL) {
      kinsolData->numericalJacobian = TRUE;
      flag = KINSetJacFn(kinsolData->kinsolMemory, nlsSharedJac);
      checkReturnFlag_SUNDIALS(flag, SUNDIALS_KINLS_FLAG, "KINSetJacFn");
      if (flag < 0) {
        return FALSE;
      }
    }
    break;
  /* the step got too small but the residual is not (checked by the caller) */
  case KIN_STEP_LT_STPTOL:
    break;
  case KIN_LINESEARCH_BCFAIL:
    KINGetNumBetaCondFails(kinsolData->kinsolMemory, &outL);
    warningStreamPrint(
        OMC_LOG_NLS_V, 0,
        "kinsols runs into issues with beta-condition fails: %ld\n", outL);
    break;
  default:
    errorStreamPrint(OMC_LOG_STDOUT, 0,
                     "kinsol has a serious solving issue ERROR %d\n",
                     errorCode);
    return FALSE;
    break;
  }

  KINGetFuncNorm(kinsolData->kinsolMemory, &fNorm);
  if (errorCode != KIN_STEP_LT_STPTOL && fNorm < FTOL_WITH_LESS_ACCURACY) {
    warningStreamPrint(OMC_LOG_NLS_V, 0, "KINSOL: Move forward with a less accurate solution.");
    KINSetFuncNormTol(kinsolData->kinsolMemory, FTOL_WITH_LESS_ACCURACY);
    KINSetScaledStepTol(kinsolData->kinsolMemory, FTOL_WITH_LESS_ACCURACY);
    kinsolData->resetTol = TRUE;
    return TRUE;
  }
  warningStreamPrint(OMC_LOG_NLS_V, 0, "KINSOL: Current status of fx = %f", fNorm);

  /* reconfigure kinsol for another try */
  switch (kinsolData->retries) {
  case 0:
    /* try line-search with old values */
    nlsKinsolResetInitial(data, kinsolData, nlsData, INITIAL_OLDVALUES);
    kinsolData->kinsolStrategy = KIN_LINESEARCH;
    break;
  case 1:
    /* try without line-search */
    nlsKinsolResetInitial(data, kinsolData, nlsData, INITIAL_EXTRAPOLATION);
    kinsolData->kinsolStrategy = KIN_NONE;
    break;
  case 2:
    /* try with exact newton  */
    nlsKinsolResetInitial(data, kinsolData, nlsData, INITIAL_EXTRAPOLATION);
    KINSetMaxSetupCalls(kinsolData->kinsolMemory, 1);
    kinsolData->kinsolStrategy = KIN_LINESEARCH;
    break;
  default:
    /* Too many retries */
    return FALSE;
    break;
  }

  return TRUE;
}

/**
 * @brief Set sign constraints from the min and max attributes of the iteration variables.
 *
 * Only for variables whose initial guess fulfills the constraint clearly,
 * otherwise KINSol() rejects the initial guess or cannot leave the bound.
 *
 * @param kinsolData  Kinsol data with the initial guess.
 * @param nlsData     Nonlinear system data with min and max values.
 */
static void nlsKinsolSetConstraints(NLS_KINSOL_DATA *kinsolData, NONLINEAR_SYSTEM_DATA *nlsData) {
  int i, flag;
  double *x = NV_DATA_S(kinsolData->initialGuess);
  double *c = NV_DATA_S(kinsolData->constraints);
  double tol;

  if (nlsData->scaled->min == NULL || nlsData->scaled->max == NULL) {
    return;
  }

  for (i = 0; i < kinsolData->size; i++) {
    c[i] = 0.0;
    /* a variable on the bound, up to rounding, would block every step that points outside */
    tol = sqrt(DBL_EPSILON) * nlsData->scaled->positiveNominal[i];
    if (nlsData->scaled->min[i] >= 0.0 && x[i] > tol) {
      c[i] = nlsData->scaled->min[i] > 0.0 ? 2.0 : 1.0;    /* x > 0 or x >= 0 */
    } else if (nlsData->scaled->max[i] <= 0.0 && x[i] < -tol) {
      c[i] = nlsData->scaled->max[i] < 0.0 ? -2.0 : -1.0;  /* x < 0 or x <= 0 */
    }
  }
  flag = KINSetConstraints(kinsolData->kinsolMemory, kinsolData->constraints);
  checkReturnFlag_SUNDIALS(flag, SUNDIALS_KIN_FLAG, "KINSetConstraints");
}

/**
 * @brief Solve non-linear system with KINSol
 *
 * @param data                Runtime data struct.
 * @param threadData          Thread data for error handling.
 * @param nlsData             Pointer to non-linear system data.
 * @return NLS_SOLVER_STATUS  Return NLS_SOLVED on success and NLS_FAILED otherwise.
 */
NLS_SOLVER_STATUS nlsKinsolSolve(DATA* data, threadData_t* threadData, NONLINEAR_SYSTEM_DATA* nlsData, const SCALING_DATA *scaled) {

  NLS_KINSOL_DATA *kinsolData = (NLS_KINSOL_DATA *)nlsData->solverData;
  int eqSystemNumber = nlsData->equationIndex;
  int indexes[2] = {1, eqSystemNumber};
  kinsolData->userData->threadData = threadData;

  int flag;
  long nFEval;
  modelica_boolean success = FALSE;
  modelica_boolean retry = TRUE;
  modelica_boolean stalled;
  NLS_SOLVER_STATUS solver_status;
  double *xStart = NV_DATA_S(kinsolData->initialGuess);
  double fNormValue;

  if (kinsolData->revision != scaled->revision)
    checkReturnFlag_SUNDIALS(KINSetNoInitSetup(kinsolData->kinsolMemory, SUNFALSE),
                             SUNDIALS_KIN_FLAG, "KINSetNoInitSetup");

  checkReturnFlag_SUNDIALS(KINSetFuncNormTol(kinsolData->kinsolMemory, scaled->ftol),
                           SUNDIALS_KIN_FLAG, "KINSetFuncNormTol");
  checkReturnFlag_SUNDIALS(KINSetScaledStepTol(kinsolData->kinsolMemory, scaled->xtol),
                           SUNDIALS_KIN_FLAG, "KINSetScaledStepTol");

  infoStreamPrintWithEquationIndexes(OMC_LOG_NLS_V, omc_dummyFileInfo, 1, indexes,
    "Start solving Non-Linear System %d (size %d) at time %g with Kinsol Solver",
    eqSystemNumber, (int) nlsData->size, data->localData[0]->timeValue);

  /* Solve nonlinear system with KINSol() */
  kinsolData->retries = 0;
  do {
    nlsKinsolResetInitial(data, kinsolData, nlsData, INITIAL_EXTRAPOLATION);

    /* Set maximum step size */
    nlsKinsolSetMaxNewtonStep(kinsolData, kinsolData->maxstepfactor);

    /* Keep the sign of variables with a non-negative min or non-positive max attribute */
    nlsKinsolSetConstraints(kinsolData, nlsData);

    /* Dump configuration */
    nlsKinsolConfigPrint(kinsolData, nlsData);

    flag = KINSol(
        kinsolData->kinsolMemory,   /* KINSol memory block */
        kinsolData->initialGuess,   /* initial guess on input; solution vector */
        kinsolData->kinsolStrategy, /* global strategy choice */
        kinsolData->ones,         /* scaling vector, for the variable cc */
        kinsolData->ones);        /* scaling vector for function values fval */

    if (flag < 0 && kinsolData->attemptRetry) {
      warningStreamPrint(OMC_LOG_NLS, 0, "KINSol finished with errorCode %d.", flag);
    } else {
      infoStreamPrint(OMC_LOG_NLS_V, 0, "KINSol finished with errorCode %d.", flag);
    }
    /* a step below the tolerance only solves the system if the residual is small */
    stalled = FALSE;
    if (flag == KIN_STEP_LT_STPTOL) {
      /* KINGetFuncNorm is not set if no step was taken, evaluate the scaled residual */
      fNormValue = scalingResidual(scaled, xStart, scaled->resValues) ? INFINITY
        : _omc_gen_euclideanVectorNorm(scaled->resValues, nlsData->size);
      stalled = !(fNormValue < FTOL_WITH_LESS_ACCURACY);
      if (stalled) {
        warningStreamPrint(OMC_LOG_NLS_V, 0, "KINSOL: Step below tolerance but fx = %g is not small.", fNormValue);
      }
    }

    /* Try to handle recoverable errors */
    retry = (flag < 0 || stalled) && kinsolData->attemptRetry && nlsKinsolErrorHandler(flag, data, nlsData, kinsolData);

    /* solution found */
    if ((flag == KIN_SUCCESS) || (flag == KIN_INITIAL_GUESS_OK) ||
        (flag == KIN_STEP_LT_STPTOL && !stalled)) {
      success = TRUE;
    }
    kinsolData->retries++;

    /* write statistics */
    KINGetNumNonlinSolvIters(kinsolData->kinsolMemory, &nFEval);
    nlsData->numberOfIterations += nFEval;

    infoStreamPrint(OMC_LOG_NLS_V, 0, "Next try? success = %d, retry = %d, retries = %d = %s\n",
                    success, retry, kinsolData->retries,
                    !success && !retry && kinsolData->retries < RETRY_MAX ? "true" : "false");
  } while (!success && retry && kinsolData->retries < RETRY_MAX);

  kinsolData->solved = success ? (kinsolData->resetTol ? NLS_SOLVED_LESS_ACCURACY : NLS_SOLVED) : NLS_FAILED;
  if (kinsolData->resetTol) {
    KINSetFuncNormTol(kinsolData->kinsolMemory, scaled->ftol);
    KINSetScaledStepTol(kinsolData->kinsolMemory, scaled->xtol);
    kinsolData->resetTol = FALSE;
  }

  if (success) {
    memcpy(nlsData->scaled->nlsx, xStart, nlsData->size * (sizeof(double)));
  }
  /* KINSOL keeps its Jacobian between calls only within the same scaling */
  kinsolData->revision = success ? scaled->revision : 0;

  messageClose(OMC_LOG_NLS_V);

  return kinsolData->solved;
}
