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

/*! \file nonlinearSolverHybrd.c
 *
 *
 */

#ifdef __cplusplus
extern "C" {
#endif

#include <math.h>
#include <stdlib.h>
#include <string.h> /* memcpy */

#include "../simulation_info_json.h"
#include "../jacobian_util.h"
#include "../../util/omc_error.h"
#include "../../util/varinfo.h"
#include "model_help.h"
#include "../../gc/omc_gc.h"

#include "nonlinearSystem.h"
#include "nonlinearSolverHybrd.h"
#include "scaling.h"

extern double enorm_(integer *n, double *x);

static void wrapper_fvec_hybrj(const integer *n_p, const double* x, double* f, double* fjac, const integer* ldjac, integer* iflag, void* userData);

/**
 * @brief Allocate memory for non-linear hybrid solver.
 *
 * @param size            Size of non-linear system.
 * @param userData        Information about the non-linear system (number, Jacobian, data, threadData, ...)
 * @return DATA_HYBRD*    Pointer to allocated hybrid data.
 */
DATA_HYBRD* allocateHybrdData(size_t size, NLS_USERDATA* userData)
{
  DATA_HYBRD* hybrdData = (DATA_HYBRD*) malloc(sizeof(DATA_HYBRD));
  assertStreamPrint(NULL, hybrdData != NULL, "allocationHybrdData() failed!");

  const size_t jacCols = size + 1;

  hybrdData->initialized = FALSE;

  hybrdData->n = size;
  hybrdData->x = (double*) malloc((size+1)*sizeof(double));
  hybrdData->fvec = (double*) calloc(size, sizeof(double));
  hybrdData->maxfev = size*10000;
  hybrdData->diag = (double*) malloc(size*sizeof(double));
  hybrdData->mode = 1;
  hybrdData->factor = 100.0;
  hybrdData->nprint = -1;
  hybrdData->info = 0;
  hybrdData->nfev = 0;
  hybrdData->njev = 0;
  hybrdData->fjac = (double*) calloc((size*jacCols), sizeof(double));
  hybrdData->ldfjac = size;
  hybrdData->r__ = (double*) malloc(((size*(size+1))/2)*sizeof(double));
  hybrdData->lr = (size*(size + 1)) / 2;
  hybrdData->qtf = (double*) malloc(size*sizeof(double));
  hybrdData->wa1 = (double*) malloc(size*sizeof(double));
  hybrdData->wa2 = (double*) malloc(size*sizeof(double));
  hybrdData->wa3 = (double*) malloc(size*sizeof(double));
  hybrdData->wa4 = (double*) malloc(size*sizeof(double));

  hybrdData->numberOfIterations = 0;
  hybrdData->numberOfFunctionEvaluations = 0;

  hybrdData->userData = userData;

  return hybrdData;
}

/**
 * @brief Free hybrid solver data.
 *
 * @param hybrdData   Pointer to hybrid data.
 */
void freeHybrdData(DATA_HYBRD* hybrdData)
{
  free(hybrdData->x);
  free(hybrdData->fvec);
  free(hybrdData->diag);
  free(hybrdData->fjac);
  free(hybrdData->r__);
  free(hybrdData->qtf);
  free(hybrdData->wa1);
  free(hybrdData->wa2);
  free(hybrdData->wa3);
  free(hybrdData->wa4);

  freeNlsUserData(hybrdData->userData);

  free(hybrdData);
  return;
}

/*! \fn printHybrdVector
 *
 *  \param [in]  [vector]
 *  \param [in]  [size]
 *  \param [in]  [logLevel]
 *  \param [in]  [name]
 *
 *  \author wbraun
 */
static void printHybrdVector(const double *vector, const integer size, const int logLevel, const char *name)
{
  int i;
  if (!OMC_ACTIVE_STREAM(logLevel)) return;
  infoStreamPrint(logLevel, 1, "%s", name);
  for(i=0; i<size; i++)
    infoStreamPrint(logLevel, 0, "[%2d] %20.12g", i, vector[i]);
  messageClose(logLevel);
}

/*! \fn printStatus
 *
 *  \param [in]  [solverData]
 *  \param [in]  [nfunc_evals]
 *  \param [in]  [xerror]
 *  \param [in]  [xerror_scaled]
 *  \param [in]  [logLevel]
 *
 *  \author wbraun
 */
static void printStatus(DATA *data, DATA_HYBRD *solverData, int eqSystemNumber, const int *nfunc_evals, const double *xerror, const double *xerror_scaled, const int logLevel)
{
  long i;

  if (!OMC_ACTIVE_STREAM(logLevel)) return;
  infoStreamPrint(logLevel, 1, "nls status");

  infoStreamPrint(logLevel, 1, "variables");
  for(i=0; i<solverData->n; i++)
    infoStreamPrint(logLevel, 0, "[%ld] %s  = %.20e\n - scaling factor internal = %.16e", i+1,
                    modelInfoGetEquationVar(&data->modelData->modelDataXml,eqSystemNumber, i),
                    solverData->x[i], solverData->diag[i]);
  messageClose(logLevel);

  infoStreamPrint(logLevel, 1, "functions");
  for(i=0; i<solverData->n; i++)
    infoStreamPrint(logLevel, 0, "res[%ld] = %.20e", i+1, solverData->fvec[i]);
  messageClose(logLevel);

  infoStreamPrint(logLevel, 1, "statistics");
  infoStreamPrint(logLevel, 0, "nfunc = %d\nerror = %.20e\nerror_scaled = %.20e", *nfunc_evals, *xerror, *xerror_scaled);
  messageClose(logLevel);

  messageClose(logLevel);

}

/**
 * @brief Calculate numeric Jacobian matrix J(x).
 *
 * Using finite differences method.
 *
 * @param hybrdUserData   Pointer to hybrid solver user data.
 * @param jac             Contains values of Jacobian J(x) on exit.
 * @param x               Vector x.
 * @param f               Residual values f(x).
 * @return int            Return 0 on success.
 */
static void wrapper_fvec_hybrj(const integer *n_p, const double* x, double* f,
                                double* fjac, const integer* ldjac, integer* iflag, void* context)
{
  NLS_USERDATA *userData = context;
  const SCALING_DATA *scaled = userData->nlsData->scaled;
  DATA_HYBRD *hybrdData = userData->nlsData->solverData;
  int status = 0;
  if (*iflag == 1)
  {
    if(OMC_ACTIVE_STREAM(OMC_LOG_NLS_RES))
    {
      infoStreamPrint(OMC_LOG_NLS_RES, 0, "-- residual function call %d --", (int)hybrdData->nfev);
      printHybrdVector(x, *n_p, OMC_LOG_NLS_RES, "x vector (scaled)");
    }
    status = scalingResidual(scaled, x, f);
    hybrdData->numberOfFunctionEvaluations++;
    if(OMC_ACTIVE_STREAM(OMC_LOG_NLS_RES))
    {
      printHybrdVector(f, *n_p, OMC_LOG_NLS_RES, "residuals (scaled)");
      infoStreamPrint(OMC_LOG_NLS_RES, 0, "-- end of residual function call %d --", (int)hybrdData->nfev);
    }
  }
  else if (*iflag == 2)
  {
    /* At the start point this is the Jacobian of the scaling, evaluated with
     * solveContinuous set. The relations are those of the start point either way. */
    const modelica_boolean continuous = userData->data->simulationInfo->solveContinuous;
    userData->data->simulationInfo->solveContinuous = FALSE;
    SYSTEM_MATRIX matrix = {.format = OMC_MATRIX_DENSE, .rows = *n_p,
      .columns = *n_p, .leadingDimension = *ldjac, .values = fjac};
    status = scalingJacobian(scaled, x, &matrix, FALSE);
    if (!status && OMC_ACTIVE_STREAM(OMC_LOG_NLS_JAC))
    {
      char *buffer = malloc(*n_p * 25 * sizeof(char));
      infoStreamPrint(OMC_LOG_NLS_JAC, 1, "jacobian matrix [%dx%d]", (int)*n_p, (int)*n_p);
      for (int i = 0; i < *n_p; i++)
      {
        char *p = buffer;
        for (int j = 0; j < *n_p; j++)
          p += sprintf(p, "%20.12g ", fjac[i * *ldjac + j]);
        infoStreamPrint(OMC_LOG_NLS_JAC, 0, "%s", buffer);
      }
      messageClose(OMC_LOG_NLS_JAC);
      free(buffer);
    }
    userData->data->simulationInfo->solveContinuous = continuous;
  }
  if (status == SCALING_EVAL_FAILED)
    omc_throw_again(userData->threadData);
}

/**
 * @brief Solve non-linear system with hybrid method.
 *
 * @param data                Runtime data struct.
 * @param threadData          Thread data for error handling.
 * @param nlsData             Pointer to non-linear system data.
 * @return NLS_SOLVER_STATUS  Return NLS_SOLVED on success and NLS_FAILED otherwise.
 */
NLS_SOLVER_STATUS solveHybrd(DATA *data, threadData_t *threadData, NONLINEAR_SYSTEM_DATA* nlsData, const SCALING_DATA *scaled)
{
  DATA_HYBRD* hybrdData = (DATA_HYBRD*)nlsData->solverData;
  int eqSystemNumber = nlsData->equationIndex;
  hybrdData->userData->threadData = threadData;

  int i, j;
  integer iflag = 1;
  double xerror, xerror_scaled;
  NLS_SOLVER_STATUS success = NLS_FAILED;
  modelica_boolean catchedError;
  double local_tol = scaled->ftol;
  hybrdData->xtol = scaled->xtol;
  double initial_factor = hybrdData->factor;
  int nfunc_evals = 0;
  modelica_boolean continuous = TRUE;
  int nonContinuousCase = 0;

  int giveUp = 0;
  int retries = 0;
  int retries2 = 0;
  int retries3 = 0;
  int assertCalled = 0;
  int assertRetries = 0;
  int assertMessage = 0;

  modelica_boolean* relationsPreBackup;

  relationsPreBackup = (modelica_boolean*) malloc(data->modelData->nRelations*sizeof(modelica_boolean));

  hybrdData->numberOfFunctionEvaluations = 0;

  // Initialize lambda variable
  if (nlsData->homotopySupport) {
    hybrdData->x[hybrdData->n] = 1.0;
  }
  else {
    hybrdData->x[hybrdData->n] = 0.0;
  }

  /* debug output */
  if(OMC_ACTIVE_STREAM(OMC_LOG_NLS_V))
  {
    int indexes[2] = {1,eqSystemNumber};
    infoStreamPrintWithEquationIndexes(OMC_LOG_NLS_V, omc_dummyFileInfo, 1, indexes,
      "Start solving Non-Linear System %d (size %d) at time %g with Hybrd Solver",
      eqSystemNumber, (int) nlsData->size, data->localData[0]->timeValue);

    for(i = 0; i < hybrdData->n; i++) {
      infoStreamPrint(OMC_LOG_NLS_V, 1, "%d. %s = %f", i+1, modelInfoGetEquationVar(&data->modelData->modelDataXml,eqSystemNumber, i), scaled->nlsx[i]);
      infoStreamPrint(OMC_LOG_NLS_V, 0, "    nominal = %f\nold = %f\nextrapolated = %f",
          scaled->nominalSign[i]*scaled->positiveNominal[i], scaled->nlsxOld[i], scaled->nlsxExtrapolation[i]);
      messageClose(OMC_LOG_NLS_V);
    }
    messageClose(OMC_LOG_NLS_V);
  }

  /* set x vector */
  if(data->simulationInfo->discreteCall)
    memcpy(hybrdData->x, scaled->nlsx, hybrdData->n*(sizeof(double)));
  else
    memcpy(hybrdData->x, scaled->nlsxExtrapolation, hybrdData->n*(sizeof(double)));

  /* start solving loop */
  while(!giveUp && !success)
  {
    /* constrain x */
    for(i=0; i<hybrdData->n; i++)
      hybrdData->x[i] = fmax(scaled->min[i], fmin(hybrdData->x[i], scaled->max[i]));

    /* set residual function continuous */
    data->simulationInfo->solveContinuous = continuous;

    giveUp = 1;

    /* try */
    {
      catchedError = TRUE;
      OMC_TRY_INTERNAL(simulationJumpBuffer)
      hybrj_(wrapper_fvec_hybrj, &hybrdData->n, hybrdData->x,
          hybrdData->fvec, hybrdData->fjac, &hybrdData->ldfjac, &hybrdData->xtol,
          &hybrdData->maxfev, hybrdData->diag, &hybrdData->mode, &hybrdData->factor,
          &hybrdData->nprint, &hybrdData->info, &hybrdData->nfev, &hybrdData->njev, hybrdData->r__,
          &hybrdData->lr, hybrdData->qtf, hybrdData->wa1, hybrdData->wa2,
          hybrdData->wa3, hybrdData->wa4, hybrdData->userData);

      /* The residual raised: skip the success tail, so the retry counter
         below keeps counting. */
      if (OMC_ERROR_RAISED()) {
        OMC_ERROR_CLEAR();
      } else {
      if(assertCalled)
      {
        infoStreamPrint(OMC_LOG_NLS_V, 0, "After assertions failed, found a solution for which assertions did not fail.");
        memcpy(scaled->nlsxOld, hybrdData->x, hybrdData->n * sizeof(double));
      }
      assertRetries = 0;
      assertCalled = 0;
      catchedError = FALSE;
      }
      OMC_CATCH_INTERNAL(simulationJumpBuffer)
      /* catch */
      if (catchedError)
      {
        if (!assertMessage)
        {
          if (OMC_ACTIVE_WARNING_STREAM(OMC_LOG_STDOUT))
          {
            if(data->simulationInfo->initial)
              warningStreamPrint(OMC_LOG_STDOUT, 1, "While solving non-linear system an assertion failed during initialization.");
            else
              warningStreamPrint(OMC_LOG_STDOUT, 1, "While solving non-linear system an assertion failed at time %g.", data->localData[0]->timeValue);
            warningStreamPrint(OMC_LOG_STDOUT, 0, "The non-linear solver tries to solve the problem that could take some time.");
            warningStreamPrint(OMC_LOG_STDOUT, 0, "It could help to provide better start-values for the iteration variables.");
            if (!OMC_ACTIVE_STREAM(OMC_LOG_NLS_V))
              warningStreamPrint(OMC_LOG_STDOUT, 0, "For more information simulate with -lv LOG_NLS_V");
            messageCloseWarning(OMC_LOG_STDOUT);
          }
          assertMessage = 1;
        }

        hybrdData->info = -1;
        xerror_scaled = 1;
        xerror = 1;
        assertCalled = 1;
      }
    }

    /* reset residual function continuous */
    data->simulationInfo->solveContinuous = !continuous;

    /* check for proper inputs */
    if(hybrdData->info == 0) {
      printErrorEqSyst(IMPROPER_INPUT, modelInfoGetEquation(&data->modelData->modelDataXml, eqSystemNumber),
                       data->localData[0]->timeValue);
    }

    if(hybrdData->info != -1)
    {
      /* evaluate with discontinuities */
      if(data->simulationInfo->discreteCall){
        catchedError = TRUE;

        data->simulationInfo->solveContinuous = FALSE;

        /* try */
        OMC_TRY_INTERNAL(simulationJumpBuffer)
        wrapper_fvec_hybrj(&hybrdData->n, hybrdData->x, hybrdData->fvec, hybrdData->fjac, &hybrdData->ldfjac, &iflag, hybrdData->userData);
        if (OMC_ERROR_RAISED()) { OMC_ERROR_CLEAR(); } else { catchedError = FALSE; }
        OMC_CATCH_INTERNAL(simulationJumpBuffer)
        /* catch */
        if (catchedError)
        {
          warningStreamPrint(OMC_LOG_STDOUT, 0, "Non-Linear Solver try to handle a problem with a called assert.");

          hybrdData->info = -1;
          xerror_scaled = 1;
          xerror = 1;
          assertCalled = 1;
        }

        updateRelationsPre(data);
      }
    }

    if(hybrdData->info != -1)
    {
      xerror_scaled = xerror = enorm_(&hybrdData->n, hybrdData->fvec);
    }

    /* reset non-contunuousCase */
    if(nonContinuousCase && xerror > local_tol && xerror_scaled > local_tol)
    {
      memcpy(data->simulationInfo->relationsPre, relationsPreBackup, sizeof(modelica_boolean)*data->modelData->nRelations);
      nonContinuousCase = 0;
    }

    if(hybrdData->info < 4 && xerror > local_tol && xerror_scaled > local_tol)
      hybrdData->info = 4;

    /* solution found */
    if(hybrdData->info == 1 || xerror <= local_tol || xerror_scaled <= local_tol)
    {

      success = NLS_SOLVED;
      nfunc_evals += hybrdData->nfev;
      if (OMC_ACTIVE_STREAM(OMC_LOG_NLS_V)){
        infoStreamPrint(OMC_LOG_NLS_V, 1, "System solved");
        infoStreamPrint(OMC_LOG_NLS_V, 0, "%d retries\n%d restarts", retries, retries2+retries3);
        messageClose(OMC_LOG_NLS_V);
      }

      /* take the solution */
      memcpy(scaled->nlsx, hybrdData->x, hybrdData->n*(sizeof(double)));

      /* try */
      {
        catchedError = TRUE;
        OMC_TRY_INTERNAL(simulationJumpBuffer)
        wrapper_fvec_hybrj(&hybrdData->n, hybrdData->x, hybrdData->fvec, hybrdData->fjac, &hybrdData->ldfjac, &iflag, hybrdData->userData);
        if (OMC_ERROR_RAISED()) { OMC_ERROR_CLEAR(); } else { catchedError = FALSE; }
        OMC_CATCH_INTERNAL(simulationJumpBuffer)
        /* catch */
        if (catchedError) {
          warningStreamPrint(OMC_LOG_STDOUT, 0, "Non-Linear Solver try to handle a problem with a called assert.");

          hybrdData->info = 4;
          xerror_scaled = 1;
          xerror = 1;
          assertCalled = 1;
          success = NLS_FAILED;
          giveUp = 0;
        }
      }
    }
    else if((hybrdData->info == 4 || hybrdData->info == 5) && assertRetries < 1+hybrdData->n && assertCalled)
    {
      /* case only used, when the Modelica code called an assert
       * then, we try to modify start values to avoid the assert call.*/
      int i;

      memcpy(hybrdData->x, scaled->nlsxOld, hybrdData->n*(sizeof(double)));

      /* set all zero values to nominal values */
      if(assertRetries < 1)
      {
        for(i=0; i<hybrdData->n; i++)
        {
          if(scaled->nlsx[i] == 0)
          {
            scaled->nlsx[i] = scaled->nominalSign[i]*scaled->positiveNominal[i];
            hybrdData->x[i] = scaled->nlsx[i];
          }
        }
      }
      /* change initial guess values one by one */
      else if(assertRetries < hybrdData->n+1)
      {
        i = assertRetries-1;
        hybrdData->x[i] += 0.01*scaled->nominalSign[i]*scaled->positiveNominal[i];
      }

      giveUp = 0;
      nfunc_evals += hybrdData->nfev;
      assertRetries++;
      if(OMC_ACTIVE_STREAM(OMC_LOG_NLS_V))
      {
        infoStreamPrint(OMC_LOG_NLS_V, 0, " - try to handle a problem with a called assert vary initial value a bit. (Retry: %d)",assertRetries);
        printStatus(data, hybrdData, eqSystemNumber, &nfunc_evals, &xerror, &xerror_scaled, OMC_LOG_NLS_V);
      }
    }
    else if((hybrdData->info == 4 || hybrdData->info == 5) && retries < 3)
    {
      /* first try to decrease factor */

      /* set x vector */
      if(data->simulationInfo->discreteCall)
        memcpy(hybrdData->x, scaled->nlsx, hybrdData->n*(sizeof(double)));
      else
        memcpy(hybrdData->x, scaled->nlsxExtrapolation, hybrdData->n*(sizeof(double)));

      hybrdData->factor = hybrdData->factor / 10.0;

      retries++;
      giveUp = 0;
      nfunc_evals += hybrdData->nfev;
      if(OMC_ACTIVE_STREAM(OMC_LOG_NLS_V))
      {
        infoStreamPrint(OMC_LOG_NLS_V, 0, " - iteration making no progress:\t decreasing initial step bound to %f.", hybrdData->factor);
        printStatus(data, hybrdData, eqSystemNumber, &nfunc_evals, &xerror, &xerror_scaled, OMC_LOG_NLS_V);
      }
    }
    else if((hybrdData->info == 4 || hybrdData->info == 5) && retries < 4)
    {
      /* try to vary the initial values */

      for(i = 0; i < hybrdData->n; i++)
        hybrdData->x[i] += scaled->nominalSign[i]*scaled->positiveNominal[i] * 0.1;

      hybrdData->factor = initial_factor;
      retries++;
      giveUp = 0;
      nfunc_evals += hybrdData->nfev;

      if(OMC_ACTIVE_STREAM(OMC_LOG_NLS_V))
      {
        infoStreamPrint(OMC_LOG_NLS_V, 0, "iteration making no progress:\t vary solution point by 1%%.");
        printStatus(data, hybrdData, eqSystemNumber, &nfunc_evals, &xerror, &xerror_scaled, OMC_LOG_NLS_V);
      }
    }
    else if((hybrdData->info == 4 || hybrdData->info == 5) && retries < 5  && data->simulationInfo->discreteCall)
    {
      /* try to solve non-continuous
       * work-a-round: since other wise some model does
       * stuck in event iteration. e.g.: Modelica.Mechanics.Rotational.Examples.HeatLosses
       */

      memcpy(hybrdData->x, scaled->nlsxOld, hybrdData->n*(sizeof(double)));
      retries++;

      /* try to solve a discontinuous system */
      continuous = FALSE;

      nonContinuousCase = 1;
      memcpy(relationsPreBackup, data->simulationInfo->relationsPre, sizeof(modelica_boolean)*data->modelData->nRelations);

      giveUp = 0;
      nfunc_evals += hybrdData->nfev;
      if(OMC_ACTIVE_STREAM(OMC_LOG_NLS_V)) {
        infoStreamPrint(OMC_LOG_NLS_V, 0, " - iteration making no progress:\t try to solve a discontinuous system.");
        printStatus(data, hybrdData, eqSystemNumber, &nfunc_evals, &xerror, &xerror_scaled, OMC_LOG_NLS_V);
      }
    /* Then try with old values (instead of extrapolating )*/
    } else if((hybrdData->info == 4 || hybrdData->info == 5) && retries2 < 1) {
      /* set x vector */
      memcpy(hybrdData->x, scaled->nlsxOld, hybrdData->n*(sizeof(double)));


      continuous = TRUE;
      hybrdData->factor = initial_factor;

      retries = 0;
      retries2++;
      giveUp = 0;
      nfunc_evals += hybrdData->nfev;
      if(OMC_ACTIVE_STREAM(OMC_LOG_NLS_V)) {
        infoStreamPrint(OMC_LOG_NLS_V, 0, " - iteration making no progress:\t use old values instead extrapolated.");
        printStatus(data, hybrdData, eqSystemNumber, &nfunc_evals, &xerror, &xerror_scaled, OMC_LOG_NLS_V);
      }
    /* try to vary the initial values */
    } else if((hybrdData->info == 4 || hybrdData->info == 5) && retries2 < 2) {
      /* set x vector */
      if(data->simulationInfo->discreteCall)
        memcpy(hybrdData->x, scaled->nlsx, hybrdData->n*(sizeof(double)));
      else
        memcpy(hybrdData->x, scaled->nlsxExtrapolation, hybrdData->n*(sizeof(double)));
      for(i = 0; i < hybrdData->n; i++) {
        hybrdData->x[i] *= 1.01;
      };

      retries = 0;
      retries2++;
      giveUp = 0;
      nfunc_evals += hybrdData->nfev;
      if(OMC_ACTIVE_STREAM(OMC_LOG_NLS_V)) {
        infoStreamPrint(OMC_LOG_NLS_V, 0,
            " - iteration making no progress:\t vary initial point by adding 1%%.");
        printStatus(data, hybrdData, eqSystemNumber, &nfunc_evals, &xerror, &xerror_scaled, OMC_LOG_NLS_V);
      }
    /* try to vary the initial values */
    } else if((hybrdData->info == 4 || hybrdData->info == 5) && retries2 < 3) {
      /* set x vector */
      if(data->simulationInfo->discreteCall)
        memcpy(hybrdData->x, scaled->nlsx, hybrdData->n*(sizeof(double)));
      else
        memcpy(hybrdData->x, scaled->nlsxExtrapolation, hybrdData->n*(sizeof(double)));
      for(i = 0; i < hybrdData->n; i++) {
        hybrdData->x[i] *= 0.99;
      };

      retries = 0;
      retries2++;
      giveUp = 0;
      nfunc_evals += hybrdData->nfev;
      if(OMC_ACTIVE_STREAM(OMC_LOG_NLS_V)) {
        infoStreamPrint(OMC_LOG_NLS_V, 0, " - iteration making no progress:\t vary initial point by -1%%.");
        printStatus(data, hybrdData, eqSystemNumber, &nfunc_evals, &xerror, &xerror_scaled, OMC_LOG_NLS_V);
      }
    /* try to vary the initial values */
    } else if((hybrdData->info == 4 || hybrdData->info == 5) && retries2 < 4) {
      /* set x vector */
      for(i = 0; i < hybrdData->n; i++)
        hybrdData->x[i] = scaled->nominalSign[i]*scaled->positiveNominal[i];
      retries = 0;
      retries2++;
      giveUp = 0;
      nfunc_evals += hybrdData->nfev;
      if(OMC_ACTIVE_STREAM(OMC_LOG_NLS_V)) {
        infoStreamPrint(OMC_LOG_NLS_V, 0, " - iteration making no progress:\t try scaling factor as initial point.");
        printStatus(data, hybrdData, eqSystemNumber, &nfunc_evals, &xerror, &xerror_scaled, OMC_LOG_NLS_V);
      }
    /* try without internal scaling */
    } else if((hybrdData->info == 4 || hybrdData->info == 5) && retries3 < 1) {
      /* set x vector */
      if(data->simulationInfo->discreteCall)
        memcpy(hybrdData->x, scaled->nlsx, hybrdData->n*(sizeof(double)));
      else
        memcpy(hybrdData->x, scaled->nlsxExtrapolation, hybrdData->n*(sizeof(double)));

      for(i = 0; i < hybrdData->n; i++)
        hybrdData->diag[i] = 1.0;

      retries = 0;
      retries2 = 0;
      retries3++;
      hybrdData->mode = 2;
      giveUp = 0;
      nfunc_evals += hybrdData->nfev;
      if(OMC_ACTIVE_STREAM(OMC_LOG_NLS_V)) {
        infoStreamPrint(OMC_LOG_NLS_V, 0, " - iteration making no progress:\t disable solver internal scaling.");
        printStatus(data, hybrdData, eqSystemNumber, &nfunc_evals, &xerror, &xerror_scaled, OMC_LOG_NLS_V);
      }
    } else if((hybrdData->info == 4 || hybrdData->info == 5) && retries3 < 6) {
      if(data->simulationInfo->discreteCall)
        memcpy(hybrdData->x, scaled->nlsx, hybrdData->n*(sizeof(double)));
      else
        memcpy(hybrdData->x, scaled->nlsxExtrapolation, hybrdData->n*(sizeof(double)));

      local_tol = local_tol*10;
      hybrdData->factor = initial_factor;
      hybrdData->mode = 1;

      retries = 0;
      retries2 = 0;
      retries3++;
      giveUp = 0;
      nfunc_evals += hybrdData->nfev;
      if(OMC_ACTIVE_STREAM(OMC_LOG_NLS_V)) {
        infoStreamPrint(OMC_LOG_NLS_V, 0, " - iteration making no progress:\t reduce the tolerance slightly to %e.", local_tol);
        printStatus(data, hybrdData, eqSystemNumber, &nfunc_evals, &xerror, &xerror_scaled, OMC_LOG_NLS_V);
      }
    } else if(hybrdData->info >= 2 && hybrdData->info <= 5) {

      /* while the initialization it's ok to every time a solution */
      if(!data->simulationInfo->initial){
        printErrorEqSyst(ERROR_AT_TIME, modelInfoGetEquation(&data->modelData->modelDataXml, eqSystemNumber), data->localData[0]->timeValue);
      }
      if (OMC_ACTIVE_STREAM(OMC_LOG_NLS_V)) {
        infoStreamPrint(OMC_LOG_NLS_V, 0, "### No Solution! ###\n after %d restarts", retries*retries2*retries3);
        printStatus(data, hybrdData, eqSystemNumber, &nfunc_evals, &xerror, &xerror_scaled, OMC_LOG_NLS_V);
      }
      /* take the best approximation */
      memcpy(scaled->nlsx, hybrdData->x, hybrdData->n*(sizeof(double)));

      giveUp = 1;
      success = NLS_FAILED;
      break;
    }
  }

  /* reset some solving data */
  hybrdData->factor = initial_factor;
  hybrdData->mode = 1;

  /* write statistics */
  /* iteration in hybrid are equal to the nfev numbers */
  nlsData->numberOfIterations += nfunc_evals;

  free(relationsPreBackup);

  return success;
}

#ifdef __cplusplus
}
#endif
