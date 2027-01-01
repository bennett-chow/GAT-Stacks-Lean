/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.MaximumPrinciple

/-! # Restriction of the actual coordinate operator to a closed subslab -/
set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Restricting to a nondegenerate closed subslab preserves the actual
within-time derivative and hence the actual parabolic operator, at both
subslab endpoints as well as in its interior. -/
theorem cylinderOperator_time_restrict
    {a b c d t : ℝ} (hcd : c < d) (hsub : Icc c d ⊆ Icc a b) (ht : t ∈ Icc c d)
    (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : ℝ → E → ℝ) (x : E)
    (hu : DifferentiableWithinAt ℝ (fun s => u s x) (Icc a b) t) :
    cylinderOperator c d e A drift u t x = cylinderOperator a b e A drift u t x := by
  unfold cylinderOperator
  rw [derivWithin_subset hsub ((uniqueDiffOn_Icc hcd) t ht) hu]

end RicciFlow.Analysis.Parabolic.LocalCylinder
