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

/*! \file linearSolverKlu.c
 */

#if !defined(OMC_FMI_RUNTIME)
#include "omc_config.h"
#endif

#ifdef WITH_SUITESPARSE
#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "simulation_data.h"
#include "simulation/simulation_info_json.h"
#include "util/omc_error.h"
#include "omc_math.h"
#include "util/varinfo.h"
#include "model_help.h"

#include "linearSystem.h"
#include "scaling.h"
#include "linearSolverKlu.h"

static void printMatrixCSC(int* Ap, int* Ai, double* Ax, int n);
static void printMatrixCSR(int* Ap, int* Ai, double* Ax, int n);

/*! \fn allocate memory for linear system solver Klu
 *
 */
int allocateKluData(int n_row, int n_col, int nz, void** voiddata)
{
  DATA_KLU* data = (DATA_KLU*) malloc(sizeof(DATA_KLU));
  assertStreamPrint(NULL, 0 != data, "Could not allocate data for linear solver Klu.");

  data->symbolic = NULL;
  data->numeric = NULL;

  data->n_col = n_col;
  data->n_row = n_row;
  data->nnz = nz;

  data->Ap = (int*) calloc((n_row+1),sizeof(int));
  data->Ai = (int*) calloc(nz,sizeof(int));
  data->Ax = (double*) calloc(nz,sizeof(double));
  data->map = (unsigned int*) calloc(nz,sizeof(unsigned int));
  data->pattern = NULL;
  data->work = (double*) calloc(n_col,sizeof(double));

  data->numberSolving = 0;
  data->revision = 0;
  klu_defaults(&(data->common));

  *voiddata = (void*)data;

  return 0;
}


/*! \fn free memory for linear system solver Klu
 *
 */
int freeKluData(void **voiddata)
{
  DATA_KLU* data = (DATA_KLU*) *voiddata;

  free(data->Ap);
  free(data->Ai);
  free(data->Ax);
  free(data->map);
  free(data->work);


  if(data->symbolic)
    klu_free_symbolic(&data->symbolic, &data->common);
  if(data->numeric)
    klu_free_numeric(&data->numeric, &data->common);

  return 0;
}

/* An assembled system is factorized as A^T, as by its former row-wise assembly:
 * the pivots that KLU chooses for A can give much more fill-in. */
static void setKluPattern(DATA_KLU *klu, const SPARSE_PATTERN *pattern, int n, modelica_boolean transpose)
{
  if (klu->symbolic)
    klu_free_symbolic(&klu->symbolic, &klu->common);
  if (klu->numeric)
    klu_free_numeric(&klu->numeric, &klu->common);
  klu->pattern = pattern;
  memset(klu->Ap, 0, (n + 1) * sizeof(int));
  for (int j = 0; j < n; j++)
    for (unsigned int k = pattern->leadindex[j]; k < pattern->leadindex[j + 1]; k++)
      klu->Ap[(transpose ? (int)pattern->index[k] : j) + 1]++;
  for (int j = 0; j < n; j++)
    klu->Ap[j + 1] += klu->Ap[j];
  int *next = malloc(n * sizeof(int));
  memcpy(next, klu->Ap, n * sizeof(int));
  for (int j = 0; j < n; j++)
    for (unsigned int k = pattern->leadindex[j]; k < pattern->leadindex[j + 1]; k++)
    {
      const int position = next[transpose ? (int)pattern->index[k] : j]++;
      klu->Ai[position] = transpose ? j : (int)pattern->index[k];
      klu->map[position] = k;
    }
  free(next);
}

static int residual_wrapper(double* x, double* f, RESIDUAL_USERDATA* userData, int sysNumber)
{
  return scalingResidual(userData->data->simulationInfo->linearSystemData[sysNumber].scaled, x, f);
}

/*! \fn solve linear system with Klu method
 *
 *  \param  [in]  [data]
 *                [sysNumber] index of the corresponding linear system
 *
 *
 * author: wbraun
 */
int solveKlu(DATA *data, threadData_t *threadData, int sysNumber, double* aux_x, const SCALING_DATA *scaled)
{
  RESIDUAL_USERDATA resUserData = {.data=data, .threadData=threadData, .solverData=NULL};
  LINEAR_SYSTEM_DATA* systemData = &(data->simulationInfo->linearSystemData[sysNumber]);
  DATA_KLU* solverData = (DATA_KLU*)systemData->solverData[0];
  _omc_scalar residualNorm = 0;

  int i, j, status = 0, success = 0, n = systemData->size, eqSystemNumber = systemData->equationIndex, indexes[2] = {1,eqSystemNumber};
  double tmpJacEvalTime;
  int reuseMatrixJac = (data->simulationInfo->currentContext == CONTEXT_SYM_JACOBIAN && data->simulationInfo->currentJacobianEval > 0 && solverData->revision == scaled->revision);

  infoStreamPrintWithEquationIndexes(OMC_LOG_LS, omc_dummyFileInfo, 0, indexes,
    "Start solving Linear System %d (size %d) at time %g with Klu Solver",
    eqSystemNumber, (int) systemData->size, data->localData[0]->timeValue);

  rt_ext_tp_tick(&(solverData->timeClock));
  if (!reuseMatrixJac)
  {
    const SPARSE_PATTERN *pattern = scaled->matrix.pattern;
    if (solverData->pattern != pattern)
      setKluPattern(solverData, pattern, scaled->size, !systemData->method);
    for (unsigned int k = 0; k < pattern->nnz; k++)
      solverData->Ax[k] = scaled->matrix.values[solverData->map[k]];
    solverData->common.status = KLU_OK;
  }
  memcpy(solverData->work, scaled->rhs, scaled->size * sizeof(double));
  tmpJacEvalTime = rt_ext_tp_tock(&(solverData->timeClock));
  systemData->jacobianTime += tmpJacEvalTime;
  infoStreamPrint(OMC_LOG_LS_V, 0, "###  %f  time to set Matrix A and vector b.", tmpJacEvalTime);

  if (OMC_ACTIVE_STREAM(OMC_LOG_LS_V))
  {
    infoStreamPrint(OMC_LOG_LS_V, 1, "Old solution x:");
    for(i = 0; i < solverData->n_row; ++i)
      infoStreamPrint(OMC_LOG_LS_V, 0, "[%d] %s = %g", i+1, modelInfoGetEquationVar(&data->modelData->modelDataXml,eqSystemNumber, i), aux_x[i]);
    messageClose(OMC_LOG_LS_V);

    infoStreamPrint(OMC_LOG_LS_V, 1, "Matrix A n_rows = %d", solverData->n_row);
    for (i=0; i<solverData->n_row; i++){
      infoStreamPrint(OMC_LOG_LS_V, 0, "%d. Ap => %d -> %d", i, solverData->Ap[i], solverData->Ap[i+1]);
      for (j=solverData->Ap[i]; j<solverData->Ap[i+1]; j++){
        infoStreamPrint(OMC_LOG_LS_V, 0, "A[%d,%d] = %f", i, solverData->Ai[j], solverData->Ax[j]);
      }
    }
    messageClose(OMC_LOG_LS_V);

    for (i=0; i<solverData->n_row; i++)
    {
        infoStreamPrint(OMC_LOG_LS_V, 0, "b[%d] = %e", i, solverData->work[i]);
    }
  }
  rt_ext_tp_tick(&(solverData->timeClock));

  /* symbolic pre-ordering of A to reduce fill-in of L and U */
  if (!solverData->symbolic)
  {
    infoStreamPrint(OMC_LOG_LS_V, 0, "Perform analyze settings:\n - ordering used: %d\n - current status: %d", solverData->common.ordering, solverData->common.status);
    solverData->symbolic = klu_analyze(solverData->n_col, solverData->Ap, solverData->Ai, &solverData->common);
  }

  /* if reuseMatrixJac use also previous factorization */
  if (!reuseMatrixJac)
  {
    /* compute the LU factorization of A */
    if (0 == solverData->common.status){
      if(solverData->numeric){
        /* Just refactor using the same pivots, but check that the refactor is still accurate */
        klu_refactor(solverData->Ap, solverData->Ai, solverData->Ax, solverData->symbolic, solverData->numeric, &solverData->common);
        klu_rgrowth(solverData->Ap, solverData->Ai, solverData->Ax, solverData->symbolic, solverData->numeric, &solverData->common);
        infoStreamPrint(OMC_LOG_LS_V, 0, "Klu rgrowth after refactor: %f", solverData->common.rgrowth);
        /* If rgrowth is small then do a whole factorization with new pivots (What should this tolerance be?) */
        if (solverData->common.rgrowth < 1e-3){
          klu_free_numeric(&solverData->numeric, &solverData->common);
          solverData->numeric = klu_factor(solverData->Ap, solverData->Ai, solverData->Ax, solverData->symbolic, &solverData->common);
          infoStreamPrint(OMC_LOG_LS_V, 0, "Klu new factorization performed.");
        }
      } else {
        solverData->numeric = klu_factor(solverData->Ap, solverData->Ai, solverData->Ax, solverData->symbolic, &solverData->common);
      }
    }
  }

  if (0 == solverData->common.status){
    if (1 == systemData->method){
      if (klu_solve(solverData->symbolic, solverData->numeric, solverData->n_col, 1, solverData->work, &solverData->common)){
        success = 1;
      }
    } else {
      if (klu_tsolve(solverData->symbolic, solverData->numeric, solverData->n_col, 1, solverData->work, &solverData->common)){
        success = 1;
      }
    }
  }

  infoStreamPrint(OMC_LOG_LS_V, 0, "Solve System: %f", rt_ext_tp_tock(&(solverData->timeClock)));
  solverData->revision = success ? scaled->revision : 0;

  /* print solution */
  if (1 == success){

    if (1 == systemData->method){
      /* take the solution */
      for(i = 0; i < solverData->n_row; ++i)
        aux_x[i] += solverData->work[i];

      /* update inner equations */
      residual_wrapper(aux_x, solverData->work, &resUserData, sysNumber);
      residualNorm = scalingLinearResidualNorm(scaled, aux_x, solverData->work);

      if ((isnan(residualNorm)) || (residualNorm>1e-4)) {
        warningStreamPrintWithLimit(OMC_LOG_LS, 0, ++(systemData->numberOfFailures) /* Update counter */, data->simulationInfo->maxWarnDisplays,
                                    "Failed to solve linear system of equations (no. %d) at time %f. Residual norm is %.15g.",
                                    (int)systemData->equationIndex, data->localData[0]->timeValue, residualNorm);
        success = 0;
      }
    } else {
      /* the solution is automatically in x */
      memcpy(aux_x, solverData->work, sizeof(double)*systemData->size);
    }

    if (OMC_ACTIVE_STREAM(OMC_LOG_LS_V))
    {
      if (1 == systemData->method) {
        infoStreamPrint(OMC_LOG_LS_V, 1, "Residual Norm %.15g of solution x:", residualNorm);
      } else {
        infoStreamPrint(OMC_LOG_LS_V, 1, "Solution x:");
      }
      infoStreamPrint(OMC_LOG_LS_V, 0, "System %d numVars %d.", eqSystemNumber, modelInfoGetEquation(&data->modelData->modelDataXml,eqSystemNumber).numVar);

      for(i = 0; i < systemData->size; ++i)
        infoStreamPrint(OMC_LOG_LS_V, 0, "[%d] %s = %g", i+1, modelInfoGetEquationVar(&data->modelData->modelDataXml,eqSystemNumber, i), aux_x[i]);

      messageClose(OMC_LOG_LS_V);
    }
  }
  else
  {
    warningStreamPrintWithLimit(OMC_LOG_STDOUT, 0, ++(systemData->numberOfFailures) /* Update counter */, data->simulationInfo->maxWarnDisplays,
                                "Failed to solve linear system of equations (no. %d) at time %f, system status %d.",
                                (int)systemData->equationIndex, data->localData[0]->timeValue, status);
  }
  solverData->numberSolving += 1;

  return success;
}

static
void printMatrixCSC(int* Ap, int* Ai, double* Ax, int n)
{
  int i, j, k, l;

  char **buffer = (char**)malloc(sizeof(char*)*n);
  for (l=0; l<n; l++)
  {
    buffer[l] = (char*)malloc(sizeof(char)*n*20);
    buffer[l][0] = 0;
  }

  char **p = (char**)malloc(sizeof(char*)*n);
  for (l=0; l<n; l++)
    p[l] = buffer[l];

  k = 0;
  for (i = 0; i < n; i++)
  {
    for (j = 0; j < n; j++)
    {
      if ((k < Ap[i + 1]) && (Ai[k] == j))
      {
        p[j] += sprintf(p[j], " %5g ", Ax[k]);
        k++;
      }
      else
      {
        p[j] += sprintf(p[j], " %5g ", 0.0);
      }
    }
  }
  for (l = 0; l < n; l++)
  {
    infoStreamPrint(OMC_LOG_LS_V, 0, "%s", buffer[l]);
    free(buffer[l]);
  }
  free(p);
  free(buffer);
}

static
void printMatrixCSR(int* Ap, int* Ai, double* Ax, int n)
{
  int i, j, k;
  char *buffer = (char*)malloc(sizeof(char)*n*15);
  char *q;
  k = 0;
  for (i = 0; i < n; i++)
  {
    q = buffer;
    for (j = 0; j < n; j++)
    {
      if ((k < Ap[i + 1]) && (Ai[k] == j))
      {
        q += sprintf(q, " %5.2g ", Ax[k]);
        k++;
      }
      else
      {
        q += sprintf(q, " %5.2g ", 0.0);
      }
    }
    infoStreamPrint(OMC_LOG_LS_V, 0, "%s", buffer);
  }
  free(buffer);
}

#endif
