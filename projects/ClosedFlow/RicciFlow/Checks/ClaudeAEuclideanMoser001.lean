/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EuclideanMoserBound

/-! # Axiom audit for the Euclidean local maximum principle

Prints the axiom closure of every theorem in
`RicciFlow.Analysis.Heat.EuclideanMoserBound`.
-/

set_option autoImplicit false

open RicciFlow.Analysis.Heat.ParabolicInterior

#print axioms abs_le_rpow_add_one
#print axioms sqrt_sq_add_one_le_rpow_add_two
#print axioms abs_le_sqrt_sq_add_one
#print axioms norm_fderiv_sqrt_sq_add_one_le
#print axioms abs_slice_mass_bound
#print axioms differentiableAt_slice_of_contDiffOn
#print axioms euclideanMoserBound
#print axioms euclideanParabolicInterior
