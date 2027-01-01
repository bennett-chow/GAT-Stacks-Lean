/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.GradientAlmostConstantParameters

/-! # Fourth-root decay of the gradient-almost-constant error -/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Bamler.Structure

/-- Exact fourth-root dependence of the potential-weighted fluctuation
factor on the selfsimilarity error. -/
theorem gradientPotentialFluctuationBound_eq_sqrt_sqrt_mul
    (n : ℕ) (Y L A δ : ℝ) :
    gradientPotentialFluctuationBound n Y L A δ =
      Real.sqrt (Real.sqrt δ) * gradientPotentialFluctuationBound n Y L A 1 := by
  unfold gradientPotentialFluctuationBound
  rw [show 4 * Real.sqrt (2 * L) * Real.sqrt δ * Real.sqrt (L * (1 + A)) =
    Real.sqrt δ * (4 * Real.sqrt (2 * L) * Real.sqrt (L * (1 + A))) by ring,
    Real.sqrt_mul (Real.sqrt_nonneg δ)]
  simp only [Real.sqrt_one, mul_one]
  ring

/-- The heat-residual factor decays at least as the fourth root on the
unit selfsimilarity interval. No sign condition on the passive parameters
is needed for this algebraic estimate. -/
theorem selfsimilarHeatResidualProductBound_le_sqrt_sqrt_mul
    (n : ℕ) (Y ε A : ℝ) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    selfsimilarHeatResidualProductBound n Y ε A δ ≤
      Real.sqrt (Real.sqrt δ) * selfsimilarHeatResidualProductBound n Y ε A 1 := by
  have hd : δ ≤ Real.sqrt δ := Real.le_sqrt_self_iff.mpr hδ.2
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hfirst : Real.sqrt (Real.sqrt ε⁻¹ * (δ + Real.sqrt ((n : ℝ) * δ))) ≤
      Real.sqrt (Real.sqrt δ) *
        Real.sqrt (Real.sqrt ε⁻¹ * (1 + Real.sqrt (n : ℝ))) := by
    rw [← Real.sqrt_mul (Real.sqrt_nonneg δ)]
    apply Real.sqrt_le_sqrt
    rw [Real.sqrt_mul hn]
    nlinarith only [mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg ε⁻¹)]
  have hsecond : Real.sqrt ((2 * A + 2 * ((n : ℝ) * δ) +
      Real.sqrt (ε⁻¹ + ε⁻¹ ^ 5 * A) *
        Real.sqrt (ε⁻¹ * selfsimilarPotentialMomentBound n Y 8)) / 2) ≤
      Real.sqrt ((2 * A + 2 * (n : ℝ) +
      Real.sqrt (ε⁻¹ + ε⁻¹ ^ 5 * A) *
        Real.sqrt (ε⁻¹ * selfsimilarPotentialMomentBound n Y 8)) / 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith only [mul_le_mul_of_nonneg_left hδ.2 hn]
  unfold selfsimilarHeatResidualProductBound
  simp only [mul_one]
  calc
    _ ≤ (Real.sqrt (Real.sqrt δ) *
        Real.sqrt (Real.sqrt ε⁻¹ * (1 + Real.sqrt (n : ℝ)))) *
        Real.sqrt ((2 * A + 2 * (n : ℝ) +
          Real.sqrt (ε⁻¹ + ε⁻¹ ^ 5 * A) *
            Real.sqrt (ε⁻¹ * selfsimilarPotentialMomentBound n Y 8)) / 2) :=
      mul_le_mul hfirst hsecond (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

/-- Exact square-root dependence of the comparison factor. -/
theorem selfsimilarPotentialComparisonBound_eq_sqrt_mul
    (n : ℕ) (Y ε A : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    selfsimilarPotentialComparisonBound n Y ε A δ =
      Real.sqrt δ * selfsimilarPotentialComparisonBound n Y ε A 1 := by
  unfold selfsimilarPotentialComparisonBound
  rw [Real.sqrt_mul' ε⁻¹ hδ, Real.sqrt_mul' ((n : ℝ) * ε⁻¹) hδ,
    Real.sqrt_mul' (n : ℝ) hδ]
  simp only [mul_one]
  ring

/-- The full potential-variation factor decays at least as the fourth
root, including its signed-mean contribution. -/
theorem selfsimilarPotentialVariationBound_le_sqrt_sqrt_mul
    (n : ℕ) {Y ε A δ : ℝ} (hY : 0 ≤ Y) (hε : 0 < ε)
    (hA : 0 ≤ A) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    selfsimilarPotentialVariationBound n Y ε A δ ≤
      Real.sqrt (Real.sqrt δ) * selfsimilarPotentialVariationBound n Y ε A 1 := by
  let θ := Real.sqrt (Real.sqrt δ)
  have hL : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
  have hs : Real.sqrt δ ≤ θ :=
    Real.le_sqrt_self_iff.mpr (Real.sqrt_le_one.mpr hδ.2)
  have hd : δ ≤ θ := (Real.le_sqrt_self_iff.mpr hδ.2).trans hs
  have h2 : Real.sqrt (ε⁻¹ * δ) * Real.sqrt
      ((selfsimilarBracketSecondMomentBound n Y ε + ε⁻¹ ^ 5 * A) / 2) ≤
      θ * (Real.sqrt ε⁻¹ * Real.sqrt
        ((selfsimilarBracketSecondMomentBound n Y ε + ε⁻¹ ^ 5 * A) / 2)) := by
    rw [Real.sqrt_mul' ε⁻¹ hδ.1]
    nlinarith only [mul_le_mul_of_nonneg_right hs
      (mul_nonneg (Real.sqrt_nonneg ε⁻¹) (Real.sqrt_nonneg
        ((selfsimilarBracketSecondMomentBound n Y ε + ε⁻¹ ^ 5 * A) / 2)))]
  have h3 : Real.sqrt (ε⁻¹ + ε⁻¹ ^ 5 * A) * Real.sqrt ((n : ℝ) * ε⁻¹ * δ) ≤
      θ * (Real.sqrt (ε⁻¹ + ε⁻¹ ^ 5 * A) * Real.sqrt ((n : ℝ) * ε⁻¹)) := by
    rw [Real.sqrt_mul' ((n : ℝ) * ε⁻¹) hδ.1]
    nlinarith only [mul_le_mul_of_nonneg_right hs
      (mul_nonneg (Real.sqrt_nonneg (ε⁻¹ + ε⁻¹ ^ 5 * A))
        (Real.sqrt_nonneg ((n : ℝ) * ε⁻¹)))]
  have h4 := selfsimilarHeatResidualProductBound_le_sqrt_sqrt_mul n Y ε A hδ
  have h5 := gradientPotentialFluctuationBound_eq_sqrt_sqrt_mul n Y ε⁻¹ A δ
  have hm : (2 * δ * (1 + Y / ε)) * (ε⁻¹ * (1 + A)) ≤
      θ * ((2 * (1 + Y / ε)) * (ε⁻¹ * (1 + A))) := by
    nlinarith only [mul_le_mul_of_nonneg_right hd
      (show 0 ≤ 2 * (1 + Y / ε) * (ε⁻¹ * (1 + A)) by positivity)]
  unfold selfsimilarPotentialVariationBound
  simp only [mul_one]
  calc
    _ ≤ ε⁻¹ ^ 2 * (θ * (Real.sqrt ε⁻¹ * Real.sqrt
          ((selfsimilarBracketSecondMomentBound n Y ε + ε⁻¹ ^ 5 * A) / 2)) +
        2 * (θ * (Real.sqrt (ε⁻¹ + ε⁻¹ ^ 5 * A) * Real.sqrt ((n : ℝ) * ε⁻¹)))) +
      2 * ε⁻¹ * (θ * selfsimilarHeatResidualProductBound n Y ε A 1 +
        θ * gradientPotentialFluctuationBound n Y ε⁻¹ A 1 +
        θ * ((2 * (1 + Y / ε)) * (ε⁻¹ * (1 + A)))) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add h2
          (mul_le_mul_of_nonneg_left h3 (by norm_num))) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h4 h5.le) hm)
          (mul_nonneg (by norm_num) hL))
    _ = _ := by dsimp only [θ]; ring

/-- A uniform fourth-root rate for the total gradient-almost-constant
error on the unit selfsimilarity interval. -/
theorem gradientAlmostConstantBound_le_sqrt_sqrt_mul
    (n : ℕ) {Y ε A δ : ℝ} (hY : 0 ≤ Y) (hε : 0 < ε)
    (hA : 0 ≤ A) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    gradientAlmostConstantBound n Y ε A δ ≤
      Real.sqrt (Real.sqrt δ) * gradientAlmostConstantBound n Y ε A 1 := by
  have hL : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
  have hs : Real.sqrt δ ≤ Real.sqrt (Real.sqrt δ) :=
    Real.le_sqrt_self_iff.mpr (Real.sqrt_le_one.mpr hδ.2)
  have ha : 4 * Real.sqrt (2 * ε⁻¹) * Real.sqrt δ * Real.sqrt (ε⁻¹ * (1 + A)) ≤
      Real.sqrt (Real.sqrt δ) *
        (4 * Real.sqrt (2 * ε⁻¹) * Real.sqrt (ε⁻¹ * (1 + A))) := by
    nlinarith only [mul_le_mul_of_nonneg_right hs
      (show 0 ≤ 4 * Real.sqrt (2 * ε⁻¹) * Real.sqrt (ε⁻¹ * (1 + A)) by positivity)]
  have he0 : 0 ≤ selfsimilarPotentialComparisonBound n Y ε A 1 := by
    unfold selfsimilarPotentialComparisonBound
    positivity
  have he : selfsimilarPotentialComparisonBound n Y ε A δ ≤
      Real.sqrt (Real.sqrt δ) * selfsimilarPotentialComparisonBound n Y ε A 1 := by
    rw [selfsimilarPotentialComparisonBound_eq_sqrt_mul n Y ε A hδ.1]
    exact mul_le_mul_of_nonneg_right hs he0
  have hv := selfsimilarPotentialVariationBound_le_sqrt_sqrt_mul n hY hε hA hδ
  unfold gradientAlmostConstantBound
  simp only [Real.sqrt_one, mul_one]
  calc
    _ ≤ ε⁻¹ * (Real.sqrt (Real.sqrt δ) *
        (4 * Real.sqrt (2 * ε⁻¹) * Real.sqrt (ε⁻¹ * (1 + A))) +
      (Real.sqrt (Real.sqrt δ) * selfsimilarPotentialComparisonBound n Y ε A 1) / 2 +
      ε⁻¹ * (Real.sqrt (Real.sqrt δ) * selfsimilarPotentialVariationBound n Y ε A 1) / 2) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add ha (div_le_div_of_nonneg_right he (by norm_num)))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hL) (by norm_num))) hL
    _ = _ := by ring

end RicciFlow.Bamler.Structure
