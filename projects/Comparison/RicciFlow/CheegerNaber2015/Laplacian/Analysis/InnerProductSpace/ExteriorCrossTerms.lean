/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.ExteriorBounds
import Mathlib.Algebra.Order.Chebyshev

/-! Exterior cross-term bounds which remain valid at degenerate wedges. -/
noncomputable section
open scoped BigOperators
namespace exteriorPower
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {k : ℕ}

/-- Two replacements cost two derivative norms and the remaining vector bounds. -/
theorem norm_ιMulti_update_two_le (v : Fin k → E) {L : ℝ}
    (hv : ∀ j, ‖v j‖ ≤ L) (a b : Fin k) (hab : a ≠ b) (w z : E) :
    ‖ιMulti ℝ k (Function.update (Function.update v a w) b z)‖ ≤
      ‖w‖ * ‖z‖ * L ^ (k - 2) := by
  classical
  let f := Function.update (Function.update v a w) b z
  have ha : a ∈ (Finset.univ : Finset (Fin k)).erase b := by simp [hab]
  have hcard : (((Finset.univ : Finset (Fin k)).erase b).erase a).card = k - 2 := by
    rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem (Finset.mem_univ b)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  calc
    ‖ιMulti ℝ k f‖ ≤ ∏ i, ‖f i‖ := norm_ιMulti_le_prod_norm f
    _ = ‖z‖ * (‖w‖ * ∏ i ∈ ((Finset.univ : Finset (Fin k)).erase b).erase a, ‖v i‖) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
      rw [← Finset.mul_prod_erase _ _ ha]
      simp only [f, Function.update_self, Function.update_of_ne hab]
      congr 2
      apply Finset.prod_congr rfl
      intro i hi
      have hi' := Finset.mem_erase.mp hi
      have hi'' := Finset.mem_erase.mp hi'.2
      simp [Function.update_of_ne hi'.1, Function.update_of_ne hi''.1]
    _ ≤ ‖z‖ * (‖w‖ * L ^ (k - 2)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg w)
      calc
        _ ≤ ∏ _i ∈ ((Finset.univ : Finset (Fin k)).erase b).erase a, L :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hv i)
        _ = _ := by rw [Finset.prod_const, hcard]
    _ = _ := by ring
/-- Pairing a cross term with a normalized wedge does not require a positive
lower bound on that wedge; normalization is zero at zero. -/
theorem abs_inner_ιMulti_update_two_normalized_le (v : Fin k → E) {L : ℝ}
    (hv : ∀ j, ‖v j‖ ≤ L) (a b : Fin k) (hab : a ≠ b) (w z : E)
    (ω : ⋀[ℝ]^k E) :
    |inner ℝ (ιMulti ℝ k (Function.update (Function.update v a w) b z))
      (‖ω‖⁻¹ • ω)| ≤ ‖w‖ * ‖z‖ * L ^ (k - 2) := by
  have hn : ‖‖ω‖⁻¹ • ω‖ ≤ 1 := by
    by_cases hω : ω = 0
    · simp [hω]
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hω)]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hn).trans
      (norm_ιMulti_update_two_le v hv a b hab w z))
/-- Ordered mixed replacements are bounded by the sum of squared derivative norms. -/
theorem norm_sum_ιMulti_update_two_le (v w : Fin k → E) {L : ℝ}
    (hL : 0 ≤ L) (hv : ∀ j, ‖v j‖ ≤ L) :
    ‖∑ a, ∑ b ∈ Finset.univ.erase a,
      ιMulti ℝ k (Function.update (Function.update v a (w a)) b (w b))‖ ≤
      L ^ (k - 2) * (k : ℝ) * ∑ a, ‖w a‖ ^ 2 := by
  classical
  calc
    _ ≤ ∑ a, ‖∑ b ∈ Finset.univ.erase a,
        ιMulti ℝ k (Function.update (Function.update v a (w a)) b (w b))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a, ∑ b ∈ Finset.univ.erase a,
        ‖ιMulti ℝ k (Function.update (Function.update v a (w a)) b (w b))‖ :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ a, ∑ b ∈ Finset.univ.erase a, ‖w a‖ * ‖w b‖ * L ^ (k - 2) := by
      apply Finset.sum_le_sum
      intro a _
      exact Finset.sum_le_sum fun b hb => norm_ιMulti_update_two_le v hv a b
        (Finset.mem_erase.mp hb).1.symm (w a) (w b)
    _ ≤ ∑ a, ∑ b, ‖w a‖ * ‖w b‖ * L ^ (k - 2) := by
      apply Finset.sum_le_sum
      intro a _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (pow_nonneg hL _))
    _ = L ^ (k - 2) * (∑ a, ‖w a‖) ^ 2 := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
      ring
    _ ≤ _ := by
      have hh := sq_sum_le_card_mul_sum_sq (α := ℝ)
        (s := Finset.univ) (f := fun a => ‖w a‖)
      simp only [Finset.card_univ, Fintype.card_fin] at hh
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (pow_nonneg hL (k - 2))
end exteriorPower
