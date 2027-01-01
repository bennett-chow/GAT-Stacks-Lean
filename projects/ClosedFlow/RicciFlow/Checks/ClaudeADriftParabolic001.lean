/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.DriftParabolicInteriorChildren

/-! # Axiom check for the drift parabolic interior jet bounds

`driftParabolicJetFromSup` proves the frozen `DriftParabolicJetFromSupStatement d` over the
two proved children `driftSwapUniformSmooth` and `driftSliceOperator`. -/

set_option autoImplicit false

open RicciFlow.Analysis.Heat.DriftParabolic

#print axioms driftParabolicJetFromSup
#print axioms driftParabolicJetFromSup_of_children
#print axioms driftSwapUniformSmooth
#print axioms driftSliceOperator
#print axioms sum_half_symm_mul
