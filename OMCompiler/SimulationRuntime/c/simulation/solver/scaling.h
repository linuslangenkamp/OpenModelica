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

#ifndef OMC_SCALING_H
#define OMC_SCALING_H

#include "../jacobian_util.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef enum
{
  SCALING_JACOBIAN,    /* columns max(nominal, |x|), rows by the Jacobian */
  SCALING_NOMINAL,     /* columns nominal, rows by the Jacobian */
  SCALING_ROW,         /* rows by the matrix */
  SCALING_ROW_COLUMN,  /* rows by the matrix, columns by the row-scaled matrix */
  SCALING_IDENTITY
} SCALING_POLICY;

typedef enum
{
  SCALING_ACCEPT,
  SCALING_RETURN  /* Return failed-attempt guesses without accepting a solution. */
} SCALING_ACTION;

typedef enum
{
  SCALING_READY,     /* the scaled system is ready for a solver */
  SCALING_FAILED,    /* this policy cannot scale the system, try the next one */
  SCALING_SOLVED,    /* the start point already solves the system */
  SCALING_EXHAUSTED  /* no policy is left */
} SCALING_STATE;

typedef struct SCALING_BINDING
{
  RESIDUAL_USERDATA userData;
  NONLINEAR_SYSTEM_DATA *nls;
  LINEAR_SYSTEM_DATA *ls;
  JACOBIAN *jacobian;
  double *solution;
  double toleranceFactor;
  modelica_boolean reuseScaling;
  int size;
} SCALING_BINDING;

struct SCALING_DATA
{
  int size;
  int columns;
  SCALING_POLICY policy;
  int attempt;
  unsigned long revision;
  double ftol;
  double xtol;
  double xInverseNorm;
  modelica_boolean casualTearingSet;
  double *nlsx;
  double *nlsxOld;
  double *nlsxExtrapolation;
  double *resValues;
  double *positiveNominal;
  double *nominalSign;
  double *min;
  double *max;
  SYSTEM_MATRIX matrix;
  double *rhs;
  double *fixedPoint;
  const SPARSE_PATTERN *sparsePattern;
  struct SCALING_WORK *work;
};

/* Nonzero results of scalingResidual and scalingJacobian */
#define SCALING_EVAL_FAILED 1  /* the model raised an error */
#define SCALING_NOT_FINITE 2

/* A binding starts a solve; NULL advances to the next policy. */
SCALING_STATE scalingPrepare(SCALING_DATA **scaled, const SCALING_BINDING *binding);
int scalingResidual(const SCALING_DATA *scaled, const double *z, double *g);
/* Euclidean norm of the residual g at z of a linear system, each row relative to
 * the size of its terms: g_i / (1 + sum_j |a_ij z_j|), as atol + rtol. */
double scalingLinearResidualNorm(const SCALING_DATA *scaled, const double *z, const double *g);
int scalingJacobian(const SCALING_DATA *scaled, const double *z,
                     SYSTEM_MATRIX *matrix, modelica_boolean numerical);
modelica_boolean scalingFinalize(const SCALING_DATA *scaled, const double *z, SCALING_ACTION action);
void scalingFree(SCALING_DATA *scaled);

#ifdef __cplusplus
}
#endif

#endif
