/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.GradientEnergyIdentity

/-! # Closed-slab regularity of the actual gradient energy -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- The squared norm of the actual spatial derivative is smooth on the same
closed slab, including its endpoints. This uses only the original within-slab
smoothness and the open spatial domain. -/
theorem contDiffOn_gradient_energy {J : Set ℝ} {U : Set E}
    (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U) (e : OrthonormalBasis ι ℝ E)
    {u : ℝ → E → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (J ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => ‖fderiv ℝ (u p.1) p.2‖ ^ 2) (J ×ˢ U) := by
  have hd := DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn hJ hU hu
  have he : (fun p : ℝ × E => ‖fderiv ℝ (u p.1) p.2‖ ^ 2) =
      fun p => ∑ i, fderiv ℝ (u p.1) p.2 (e i) ^ 2 := by
    funext p
    exact e.norm_dual _
  rw [he]
  exact ContDiffOn.sum (fun i _ => (hd.clm_apply contDiffOn_const).pow 2)

end RicciFlow.Analysis.Parabolic.LocalCylinder
