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

/*! File jacobian_util.h
 */

#ifndef OMC_JACOBIAN_UTIL_H
#define OMC_JACOBIAN_UTIL_H

#include "../simulation_data.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct SYSTEM_MATRIX
{
  SOLVER_MATRIX_FORMAT format;
  int rows;
  int columns;
  int leadingDimension;
  double *values;
  const SPARSE_PATTERN *pattern;
} SYSTEM_MATRIX;

typedef int (*jacobianResidual)(const void *context, const double *x, double *f);

/* The last residual call is at a perturbed point, not at x. */
int evalNumericalJacobian(jacobianResidual residual, const void *context,
                         const double *x, const double *f,
                         const double *lower, const double *upper,
                         SYSTEM_MATRIX *jacobian,
                         double *xWork, double *fWork, double *steps);

void initJacobian(JACOBIAN* jacobian, unsigned int sizeCols, unsigned int sizeRows, unsigned int sizeTmpVars, EVAL_DAG* dag, jacobianColumn_func_ptr evalColumn, jacobianColumn_func_ptr constantEqns, SPARSE_PATTERN* sparsePattern, modelica_boolean isAdjoint);
JACOBIAN* copyJacobian(JACOBIAN* source);
void freeJacobian(JACOBIAN* jac);
void freeJacobianCopy(JACOBIAN* jac);
void evalJacobian(DATA* data, threadData_t *threadData, JACOBIAN* jacobian, JACOBIAN* parentJacobian, modelica_real* jac, modelica_boolean isDense);
//void initBidirectionalRecovery(JACOBIAN* fwd);
void evalJacobianBidirectional(DATA* data, threadData_t *threadData, JACOBIAN* fwd, JACOBIAN* parentJacobian, modelica_real* jac, modelica_boolean isDense);

SPARSE_PATTERN* allocSparsePattern(unsigned int n_leadIndex, unsigned int nnz, unsigned int maxColors);
SPARSE_PATTERN* cscToCsr(const SPARSE_PATTERN* csc, unsigned int nRows);
SPARSE_PATTERN* transposeSparsePattern(const SPARSE_PATTERN* in, unsigned int nLeadOut);
void addSparsePair(SPARSE_PAIRS* pairs, unsigned int col, unsigned int row);
SPARSE_PATTERN* sparsePatternFromPairs(SPARSE_PAIRS* pairs, unsigned int nCols);
SPARSE_PATTERN* getJacobianCscPattern(JACOBIAN* jac);
void freeSparsePattern(SPARSE_PATTERN *spp);
void debugPrintSparsePattern(const SPARSE_PATTERN* sp);
void computeColumnColoring(SPARSE_PATTERN* sp, unsigned int nRows, unsigned int nCols);
void sortSparseColumns(SPARSE_PATTERN* sp, unsigned int nCols);
SPARSE_PATTERN* omc_jacobian_sparsity(DATA* data, threadData_t *threadData, const char* name);
NONLINEAR_PATTERN* allocNonlinearPattern(unsigned int numberOfVars, unsigned int numberOfEqns,
                                         unsigned int numberOfNonlinear);
NONLINEAR_PATTERN* copyNonlinearPattern(const NONLINEAR_PATTERN *p);
JACOBIAN_METHOD getRequestedJacobianMethod(threadData_t* threadData);
JACOBIAN_METHOD checkJacobianMethod(threadData_t* threadData, JACOBIAN* jacobian, JACOBIAN_METHOD jacobianMethod);
JACOBIAN_METHOD setJacobianMethod(threadData_t* threadData, JACOBIAN* jacobian);
JACOBIAN* initSymbolicOdeJacobian(DATA* data, threadData_t* threadData, JACOBIAN_METHOD* jacobianMethod, modelica_boolean requireForwardJacobian);
JACOBIAN* getSymbolicOdeJacobian(DATA* data);
void freeSymbolicOdeJacobian(DATA* data);

void freeNonlinearPattern(NONLINEAR_PATTERN *nlp);

unsigned int* getNonlinearPatternCol(NONLINEAR_PATTERN *nlp, int var_idx);
unsigned int* getNonlinearPatternRow(NONLINEAR_PATTERN *nlp, int eqn_idx);

#ifdef __cplusplus
}
#endif

#endif
