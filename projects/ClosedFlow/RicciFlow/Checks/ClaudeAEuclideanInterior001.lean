/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EuclideanParabolicInterior

/-! # Axiom check for the Euclidean parabolic interior estimate

`euclideanParabolicInterior_of_children` proves `EuclideanParabolicInteriorStatement d` over
the single named child `EuclideanMoserBoundStatement d` (a hypothesis, not an axiom). -/

set_option autoImplicit false

open RicciFlow.Analysis.Heat.ParabolicInterior

#print axioms euclideanParabolicInterior_of_children
#print axioms euclideanParabolicInterior_of_pos
#print axioms euclideanParabolicInteriorPos_of_children
#print axioms euclideanCoefficientCylinder_of_inverseMetric
#print axioms euclideanInverseMetric
#print axioms euclideanInverseMetricSmooth
#print axioms euclideanInverseMetricElliptic
#print axioms euclideanMetricDerivSmooth
#print axioms cylinderOperator_eq_of_hasDerivAt
#print axioms exists_full_jet_bound_of_mixed_le
#print axioms exists_mixed_jet_bound_of_full
#print axioms eventual_mixed_bound_of_uniformlySmooth
#print axioms eventually_bound_of_local
#print axioms christoffelContraction_uniformlySmooth
#print axioms EventuallyUniformlySmoothOn.inv
#print axioms EventuallyUniformlySmoothOn.det
#print axioms EventuallyUniformlySmoothOn.adjugate
#print axioms EventuallyUniformlySmoothOn.comp_slice
#print axioms EventuallyUniformlySmoothOn.comp_timeFlip
