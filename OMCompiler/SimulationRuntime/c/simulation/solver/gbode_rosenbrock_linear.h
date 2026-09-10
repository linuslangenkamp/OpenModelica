#ifndef GBODE_ROSENBROCK_LINEAR_H
#define GBODE_ROSENBROCK_LINEAR_H

#include "simulation_data.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct DATA_GBODE DATA_GBODE;
typedef struct GB_ROSENBROCK_LINEAR_DATA GB_ROSENBROCK_LINEAR_DATA;

GB_ROSENBROCK_LINEAR_DATA *gbRosenbrockLinearAllocate(DATA *data,
                                                       DATA_GBODE *gbData,
                                                       modelica_boolean isFast);

void gbRosenbrockLinearFree(GB_ROSENBROCK_LINEAR_DATA *linear);

void gbRosenbrockLinearScheduleFastStatesUpdate(GB_ROSENBROCK_LINEAR_DATA *linear);

int gbRosenbrockLinearPrepare(DATA *data,
                              threadData_t *threadData,
                              DATA_GBODE *gbData,
                              GB_ROSENBROCK_LINEAR_DATA *linear);

int gbRosenbrockLinearFactorize(DATA *data,
                                DATA_GBODE *gbData,
                                GB_ROSENBROCK_LINEAR_DATA *linear,
                                double diagonalWeight);

int gbRosenbrockLinearSolve(GB_ROSENBROCK_LINEAR_DATA *linear,
                            double *rhs);

#ifdef __cplusplus
};
#endif

#endif
