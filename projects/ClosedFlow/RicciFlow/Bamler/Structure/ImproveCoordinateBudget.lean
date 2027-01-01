/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Scalar budgets for the claim in `Lem_improve_coordinate`

The weight `λ = √(B₀ / (α E))` balances the arithmetic-geometric mean bound,
so the mean error is `O(√E)` and its square is `O(E)`, as in the source's
`C T^{3/2} e^{-Z²/(32 T)}`.
-/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- The balanced weight: `λ α E = B₀ / λ = √(B₀ α E)`. -/
theorem improveCoordinate_balance {B₀ α E : ℝ} (hB₀ : 0 < B₀) (hαE : 0 < α * E) :
    let l := Real.sqrt (B₀ / (α * E))
    0 < l ∧ l * (α * E) = Real.sqrt (B₀ * (α * E)) ∧
      B₀ / l = Real.sqrt (B₀ * (α * E)) ∧ Real.sqrt (B₀ * (α * E)) ^ 2 = B₀ * (α * E) := by
  intro l
  have hq : 0 < B₀ / (α * E) := div_pos hB₀ hαE
  have hl : 0 < l := Real.sqrt_pos.mpr hq
  have hsq : Real.sqrt (B₀ * (α * E)) ^ 2 = B₀ * (α * E) :=
    Real.sq_sqrt (mul_pos hB₀ hαE).le
  have hl2 : l ^ 2 = B₀ / (α * E) := Real.sq_sqrt hq.le
  have hr0 : 0 ≤ Real.sqrt (B₀ * (α * E)) := Real.sqrt_nonneg _
  have h1 : l * (α * E) = Real.sqrt (B₀ * (α * E)) := by
    have hsq1 : (l * (α * E)) ^ 2 = Real.sqrt (B₀ * (α * E)) ^ 2 := by
      rw [mul_pow, hl2, hsq, div_mul_eq_mul_div, sq, mul_div_assoc,
        mul_div_cancel_right₀ _ hαE.ne']
    exact (pow_left_inj₀ (mul_pos hl hαE).le hr0 two_ne_zero).mp hsq1
  refine ⟨hl, h1, ?_, hsq⟩
  rw [div_eq_iff hl.ne', ← h1]
  have : B₀ = l ^ 2 * (α * E) := by rw [hl2, div_mul_cancel₀ B₀ hαE.ne']
  rw [this]; ring

/-- The square-error budget of the claim. -/
theorem improveCoordinate_square_budget
    {T θ C₂ α E η δb A X r Rw l B₀ : ℝ}
    (hT : 2 ≤ T) (hθ : 0 < θ) (hθ2 : θ < 1 / 2) (hC₂ : 0 ≤ C₂) (hα : 0 ≤ α)
    (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hδη : δb ≤ η)
    (hA : A ≤ α * E + η) (hX0 : 0 ≤ X) (hX : X ≤ 2 * r + l * η)
    (hr2 : r ^ 2 = B₀ * (α * E)) (hl : 0 ≤ l)
    (hRw0 : 0 ≤ Rw) (hRw : Rw ≤ C₂ * (α * E) + (1 + 2 * C₂) * η) :
    2 * T * (δb + A) + (T - θ) * ((X / 2) / (T - θ) + Rw) ^ 2 + (δb + A) ≤
      (α + 2 * T * α + 3 * T * (B₀ * α + C₂ ^ 2 * α ^ 2)) * E +
        (4 * T + 3 * T * (l / 2 + 1 + 2 * C₂) ^ 2 + 2) * η := by
  have hlen : 1 ≤ T - θ := by linarith
  have hlen0 : 0 < T - θ := by linarith
  set m := (X / 2) / (T - θ) + Rw with hm
  have hm0 : 0 ≤ m := add_nonneg (div_nonneg (by linarith) hlen0.le) hRw0
  have hdiv : (X / 2) / (T - θ) ≤ X / 2 := div_le_self (by linarith) hlen
  set K₁ := l / 2 + 1 + 2 * C₂ with hK₁
  have hmle : m ≤ r + C₂ * (α * E) + K₁ * η := by
    rw [hm, hK₁]; nlinarith only [hdiv, hX, hRw]
  have hy : 0 ≤ C₂ * (α * E) := mul_nonneg hC₂ (mul_nonneg hα hE0)
  have hz : 0 ≤ K₁ * η := mul_nonneg (by rw [hK₁]; positivity) hη0
  have hsq3 : m ^ 2 ≤ 3 * (r ^ 2 + (C₂ * (α * E)) ^ 2 + (K₁ * η) ^ 2) := by
    have hm2 : m ^ 2 ≤ (r + C₂ * (α * E) + K₁ * η) ^ 2 := pow_le_pow_left₀ hm0 hmle 2
    nlinarith only [hm2, sq_nonneg (r - C₂ * (α * E)), sq_nonneg (r - K₁ * η),
      sq_nonneg (C₂ * (α * E) - K₁ * η)]
  have hyE : (C₂ * (α * E)) ^ 2 ≤ C₂ ^ 2 * α ^ 2 * E := by
    have : (C₂ * (α * E)) ^ 2 = C₂ ^ 2 * α ^ 2 * E * E := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hE1
  have hzη : (K₁ * η) ^ 2 ≤ K₁ ^ 2 * η := by
    have : (K₁ * η) ^ 2 = K₁ ^ 2 * η * η := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hη1
  have hTm : (T - θ) * m ^ 2 ≤ T * m ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hmain : T * m ^ 2 ≤ 3 * T * (B₀ * α * E + C₂ ^ 2 * α ^ 2 * E + K₁ ^ 2 * η) := by
    have h3 := mul_le_mul_of_nonneg_left hsq3 (by linarith : (0 : ℝ) ≤ T)
    have hin : r ^ 2 + (C₂ * (α * E)) ^ 2 + (K₁ * η) ^ 2 ≤
        B₀ * α * E + C₂ ^ 2 * α ^ 2 * E + K₁ ^ 2 * η := by
      rw [hr2]; nlinarith only [hyE, hzη]
    nlinarith only [h3, hin, hT]
  have hδA : δb + A ≤ α * E + 2 * η := by linarith
  have h2T := mul_le_mul_of_nonneg_left hδA (by linarith : (0 : ℝ) ≤ 2 * T)
  nlinarith only [hTm, hmain, h2T, hδA]

end RicciFlow.Bamler.Structure
