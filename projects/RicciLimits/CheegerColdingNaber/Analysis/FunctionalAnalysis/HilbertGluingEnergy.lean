/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! A sharp adjustable energy cost for convex interpolation and an error vector. -/
open scoped RealInnerProductSpace InnerProductSpace
namespace InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Convex interpolation preserves the weighted energy, up to an arbitrarily
small multiplicative loss and an explicit quadratic error cost. -/
theorem norm_convex_mix_add_sq_le (u v w : F) {t ε : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hε : 0 < ε) :
    ‖(t • u + (1 - t) • v) + w‖ ^ 2 ≤
      (1 + ε) * (t * ‖u‖ ^ 2 + (1 - t) * ‖v‖ ^ 2) + (1 + ε⁻¹) * ‖w‖ ^ 2 := by
  let a := t • u + (1 - t) • v
  have hmix : ‖a‖ ^ 2 ≤ t * ‖u‖ ^ 2 + (1 - t) * ‖v‖ ^ 2 := by
    have he : ‖a‖ ^ 2 = t * ‖u‖ ^ 2 + (1 - t) * ‖v‖ ^ 2 -
        t * (1 - t) * ‖u - v‖ ^ 2 := by
      dsimp only [a]
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        real_inner_smul_left, real_inner_smul_right,
        Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      ring
    rw [he]
    exact sub_le_self _ (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _))
  have he : ε⁻¹ * ‖ε • a - w‖ ^ 2 =
      ε * ‖a‖ ^ 2 - 2 * ⟪a, w⟫_ℝ + ε⁻¹ * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_of_nonneg hε.le]
    field_simp
  have hzero : 0 ≤ ε * ‖a‖ ^ 2 - 2 * ⟪a, w⟫_ℝ + ε⁻¹ * ‖w‖ ^ 2 := by
    rw [← he]
    exact mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg _)
  have hy : ‖a + w‖ ^ 2 ≤ (1 + ε) * ‖a‖ ^ 2 + (1 + ε⁻¹) * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real]
    nlinarith only [hzero]
  exact hy.trans (add_le_add
    (mul_le_mul_of_nonneg_left hmix (show 0 ≤ 1 + ε by positivity)) le_rfl)
end InnerProductSpace
