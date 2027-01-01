/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSmoothSetChartDim

/-! # Audit: `NoncollapsedRFLimitSmoothSetChartDimStatement` and its generic core

Axiom closures of the generic `exists_regularChart_dim_eq_of_mem_smoothSet`, the row chart
dimension lemma, the §2.3 statement, and the regular-dimension statement assembled over it.
-/

open RicciFlow.Bamler.Structure Bamler.MetricFlow.SmoothConvergence

#print axioms IsLocalDiffeomorph.dim_eq_of_euclidean
#print axioms exists_regularChart_dim_eq_of_mem_smoothSet
#print axioms NoncollapsedRFLimit.row_regularChart_dim_eq
#print axioms noncollapsedRFLimitSmoothSetChartDim

example : NoncollapsedRFLimitSmoothSetChartDimStatement := noncollapsedRFLimitSmoothSetChartDim

#print axioms noncollapsedRFLimitRegularDimensionAt_of_child
