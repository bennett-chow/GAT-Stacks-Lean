/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Cutoff
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! First and second derivative bounds for a cutoff times the local displacement of a neck chart. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace DifferentialGeometry.FourManifold
local notation "E" => EuclideanSpace ℝ (Fin 4)

private theorem norm_iterated_two {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E → V) (x : E) : ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_one]
  exact (norm_iteratedFDeriv_fderiv (n := 1)).symm

/-- At interior points of the transition overlap, the two mixed terms in the second
derivative carry one derivative of the cutoff and one derivative of the displacement. -/
theorem neck_cutoff_product_jets {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    {w : E → ℝ} {f : E → E} (hw : ContDiff ℝ ∞ w) (hf : ContDiffOn ℝ ∞ f U) :
    ‖fderiv ℝ (fun y => w y • f y) x‖ ≤ ‖w x‖ * ‖fderiv ℝ f x‖ +
      ‖fderiv ℝ w x‖ * ‖f x‖ ∧
    ‖fderiv ℝ (fderiv ℝ (fun y => w y • f y)) x‖ ≤
      ‖w x‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ + 2 * ‖fderiv ℝ w x‖ * ‖fderiv ℝ f x‖ +
        ‖fderiv ℝ (fderiv ℝ w) x‖ * ‖f x‖ := by
  have H (n : ℕ) := norm_iteratedFDerivWithin_smul_le hw.contDiffOn hf hU.uniqueDiffOn hx
    (show (n : ℕ∞ω) ≤ ∞ from mod_cast le_top (a := (n : ℕ∞)))
  have H₁ := H 1
  have H₂ := H 2
  norm_num [iteratedFDerivWithin_of_isOpen _ hU hx,Finset.sum_range_succ,norm_iterated_two,
    Nat.choose] at H₁ H₂
  change _ ≤ ‖w x‖ * ‖iteratedFDeriv ℝ 1 f x‖ + ‖fderiv ℝ w x‖ * ‖iteratedFDeriv ℝ 0 f x‖ at H₁
  change _ ≤ ‖w x‖ * ‖iteratedFDeriv ℝ 2 f x‖ + 2 * ‖fderiv ℝ w x‖ * ‖iteratedFDeriv ℝ 1 f x‖ +
    ‖fderiv ℝ (fderiv ℝ w) x‖ * ‖iteratedFDeriv ℝ 0 f x‖ at H₂
  exact ⟨by simpa only [norm_iteratedFDeriv_one,norm_iteratedFDeriv_zero] using H₁,
    by simpa only [norm_iterated_two,norm_iteratedFDeriv_one,norm_iteratedFDeriv_zero] using H₂⟩

end DifferentialGeometry.FourManifold
