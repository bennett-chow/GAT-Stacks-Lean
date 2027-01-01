/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The canonical operator norm is controlled by all unit real inner functionals. -/
noncomputable section
namespace ContinuousLinearMap

/-- Uniform operator bounds after every unit real inner functional bound the
original operator norm. This also covers the zero operator and zero target. -/
theorem opNorm_le_of_unit_inner_compositions
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ c : F, ‖c‖ = 1 → ‖(innerSL ℝ c).comp A‖ ≤ C) : ‖A‖ ≤ C := by
  apply opNorm_le_bound A hC
  intro v
  by_cases hv : A v = 0
  · simpa only [hv, norm_zero] using mul_nonneg hC (norm_nonneg v)
  have hn : ‖A v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let c := ‖A v‖⁻¹ • A v
  have hc : ‖c‖ = 1 := by simp [c, norm_smul, hn]
  have he : ((innerSL ℝ c).comp A) v = ‖A v‖ := by
    change inner ℝ c (A v) = ‖A v‖
    rw [show c = ‖A v‖⁻¹ • A v from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hh := (((innerSL ℝ c).comp A).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h c hc) (norm_nonneg v))
  simpa only [he, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hh
end ContinuousLinearMap
