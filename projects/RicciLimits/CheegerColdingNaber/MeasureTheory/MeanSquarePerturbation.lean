/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.MeanSquareCompactness

/-! Double mean-square approximation is stable under a vanishing source error. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace MeasureTheory

/-- Vanishing source mean-square perturbations preserve the same ambient
approximants and every original source index. Measures need not be probabilities. -/
theorem mean_square_approximation_of_lintegral_error
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    (u v : ∀ i, X i → ℝ) (A : ℕ → ∀ i, X i → ℝ)
    (hmeas : ∀ i, AEMeasurable (fun x => v i x - u i x) (μ i))
    (herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (∫⁻ x, ‖v i x - u i x‖ₑ ^ 2 ∂μ i) ≤ ENNReal.ofReal ε)
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      (∫⁻ x, ‖u i x - A m i x‖ₑ ^ 2 ∂μ i) ≤ ENNReal.ofReal ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      (∫⁻ x, ‖v i x - A m i x‖ₑ ^ 2 ∂μ i) ≤ ENNReal.ofReal ε := by
  intro ε hε
  filter_upwards [happrox (ε / 4) (by positivity)] with m hm
  filter_upwards [hm, herr (ε / 4) (by positivity)] with i hi hj
  have hsq (t : ℝ) : ‖t‖ₑ ^ 2 = ENNReal.ofReal (t ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have hpoint (x : X i) : ‖v i x - A m i x‖ₑ ^ 2 ≤
      2 * ‖v i x - u i x‖ₑ ^ 2 + 2 * ‖u i x - A m i x‖ₑ ^ 2 := by
    have hh : (v i x - A m i x) ^ 2 ≤
        2 * (v i x - u i x) ^ 2 + 2 * (u i x - A m i x) ^ 2 := by
      nlinarith [sq_nonneg ((v i x - u i x) - (u i x - A m i x))]
    simp only [hsq]
    convert ENNReal.ofReal_le_ofReal hh using 1
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc
    _ ≤ ∫⁻ x, 2 * ‖v i x - u i x‖ₑ ^ 2 + 2 * ‖u i x - A m i x‖ₑ ^ 2 ∂μ i :=
      lintegral_mono hpoint
    _ = 2 * ∫⁻ x, ‖v i x - u i x‖ₑ ^ 2 ∂μ i +
        2 * ∫⁻ x, ‖u i x - A m i x‖ₑ ^ 2 ∂μ i := by
      rw [lintegral_add_left' (((hmeas i).enorm.pow_const 2).const_mul 2),
        lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 2 * ENNReal.ofReal (ε / 4) + 2 * ENNReal.ofReal (ε / 4) :=
      add_le_add (mul_le_mul' le_rfl hj) (mul_le_mul' le_rfl hi)
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
end MeasureTheory
