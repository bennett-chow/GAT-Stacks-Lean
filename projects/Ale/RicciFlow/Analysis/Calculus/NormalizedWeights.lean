/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total derivative control for normalized finite weights

For nonnegative weights with positive sum, normalization costs at most twice
the total unnormalized derivative divided by that sum. Both the operator-norm
and full finite-direction L2 formulations are independent of the number of
weights. These are bounds for the actual quotient derivatives.
-/

namespace Real
variable {ι : Type*} [Fintype ι]

/-- Normalizing a positive-total nonnegative scalar family controls the total
variation in any real normed target without a cardinality factor. -/
theorem sum_norm_normalizedVariation_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ι → ℝ) (b : ι → F) (ha : ∀ i, 0 ≤ a i) (hs : 0 < ∑ i, a i) :
    (∑ i, ‖(∑ j, a j)⁻¹ • b i - (a i / (∑ j, a j)^2) • ∑ j, b j‖) ≤
      (2 / ∑ i, a i) * ∑ i, ‖b i‖ := by
  let S := ∑ i, a i
  have hS : 0 < S := hs
  calc
    _ ≤ ∑ i, (S⁻¹ * ‖b i‖ + (a i / S^2) * ‖∑ j, b j‖) := by
      apply Finset.sum_le_sum
      intro i _
      exact (norm_sub_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hS), abs_of_nonneg (div_nonneg (ha i) (sq_nonneg S))])
    _ = S⁻¹ * ((∑ i, ‖b i‖) + ‖∑ i, b i‖) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
      change S⁻¹ * _ + (S / S^2) * _ = _
      field_simp
    _ ≤ S⁻¹ * (2 * ∑ i, ‖b i‖) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hS.le)
      linarith [norm_sum_le Finset.univ b]
    _ = _ := by dsimp only [S]; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual Fréchet derivative of a scalar weight divided by the finite sum. -/
theorem fderiv_normalizedWeight {a : ι → E → ℝ} {x : E}
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) (hs : (∑ i, a i x) ≠ 0) (i : ι) :
    fderiv ℝ (fun y => a i y / ∑ j, a j y) x =
      (∑ j, a j x)⁻¹ • fderiv ℝ (a i) x -
        (a i x / (∑ j, a j x)^2) • ∑ j, fderiv ℝ (a j) x := by
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => (ha j).hasFDerivAt)
  have hinv := (hasDerivAt_inv hs).comp_hasFDerivAt x hsum
  have h := (ha i).hasFDerivAt.fun_mul hinv
  have hd := h.fderiv
  simpa only [Function.comp_def, ← div_eq_mul_inv, smul_smul, mul_neg, neg_smul, smul_neg,
    sub_eq_add_neg, add_comm] using hd

/-- Total operator norm of the actual normalized differentials. -/
theorem sum_norm_fderiv_normalizedWeight_le {a : ι → E → ℝ} {x : E}
    (ha : ∀ i, DifferentiableAt ℝ (a i) x)
    (ha0 : ∀ i, 0 ≤ a i x) (hs : 0 < ∑ i, a i x) :
    (∑ i, ‖fderiv ℝ (fun y => a i y / ∑ j, a j y) x‖) ≤
      (2 / ∑ i, a i x) * ∑ i, ‖fderiv ℝ (a i) x‖ := by
  simp_rw [fderiv_normalizedWeight ha hs.ne']
  exact sum_norm_normalizedVariation_le (fun i => a i x) _ ha0 hs

/-- Total finite-direction L2 norm of the normalized differentials. For an
orthonormal direction basis this is the exact sum of gradient norms. -/
theorem sum_sqrt_sum_sq_fderiv_normalizedWeight_le {a : ι → E → ℝ} {x : E}
    (ha : ∀ i, DifferentiableAt ℝ (a i) x)
    (ha0 : ∀ i, 0 ≤ a i x) (hs : 0 < ∑ i, a i x)
    {α : Type*} [Fintype α] (v : α → E) :
    (∑ i, Real.sqrt (∑ j, (fderiv ℝ (fun y => a i y / ∑ k, a k y) x (v j))^2)) ≤
      (2 / ∑ i, a i x) * ∑ i, Real.sqrt (∑ j, (fderiv ℝ (a i) x (v j))^2) := by
  let B (i : ι) : EuclideanSpace ℝ α := WithLp.toLp 2 (fun j => fderiv ℝ (a i) x (v j))
  let C (i : ι) : EuclideanSpace ℝ α :=
    WithLp.toLp 2 (fun j => fderiv ℝ (fun y => a i y / ∑ k, a k y) x (v j))
  have he (i : ι) : C i = (∑ j, a j x)⁻¹ • B i -
      (a i x / (∑ j, a j x)^2) • ∑ j, B j := by
    ext j
    simp [C, B, fderiv_normalizedWeight ha hs.ne', PiLp.sub_apply, PiLp.smul_apply]
  have h := sum_norm_normalizedVariation_le (fun i => a i x) B ha0 hs
  simp_rw [← he] at h
  simpa only [C, B, EuclideanSpace.norm_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using h

end Real
