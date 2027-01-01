/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Structure.WeakToStrongRicciFlow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Uniform tolerances and time windows for the shrinker regularity transfer

All parameters are selected from the compact-model regularity threshold before
any pole, spatial scale, or heat coordinate is specified. The finer model test
window strictly contains both the weak splitting interval and a later scalar
averaging interval. The common past also supplies the finite-past scalar bound.
-/
noncomputable section
open Set RicciFlow.Bamler.Structure

namespace RicciFlow.VolumeDichotomy

/-- Select the compact regularity tolerance, the weak-to-strong tolerance,
and the original model tolerance with strict slack. The chosen negative past
and later averaging interval are independent of every geometric test. -/
theorem exists_regularity_parameters {η₀ : ℝ} (h₀ : 0 < η₀) :
    ∃ η δ ε l u v : ℝ,
      η ∈ Ioc 0 η₀ ∧ η < 1 ∧ δ ∈ Ioo (0 : ℝ) 1 ∧
      δ ≤ weakToStrongSplittingThreshold η ∧ ε ∈ Ioo (0 : ℝ) 1 ∧
      8 * ε < δ ∧ 8 * ε < η ∧
      Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ⊆ Ioo (-ε⁻¹) (-ε) ∧
      Icc u v ⊆ Ioo (-ε⁻¹) (-ε) ∧
      splittingEnd 0 η 1 ≤ u ∧ u < v ∧ v < 0 ∧ l ≤ -1 ∧
      Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ⊆ Ioo l 0 ∧
      2 / η ≤ splittingStart 0 η 1 - l := by
  let η := min (η₀ / 2) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη₀ : η ≤ η₀ := (min_le_left _ _).trans (by linarith)
  have hη₁ : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let δ := min (η / 2) (weakToStrongSplittingThreshold η / 2)
  have hδ : 0 < δ := lt_min (by positivity)
    (half_pos (weakToStrongSplittingThreshold_pos η))
  have hδη : δ ≤ η / 2 := min_le_left _ _
  have hδ₁ : δ < 1 := by linarith
  have hδw : δ ≤ weakToStrongSplittingThreshold η :=
    (min_le_right _ _).trans (by linarith [weakToStrongSplittingThreshold_pos η])
  let ε := min δ η / 16
  have hε : 0 < ε := div_pos (lt_min hδ hη) (by norm_num)
  have heδ : 16 * ε ≤ δ := by
    dsimp only [ε]
    linarith only [min_le_left δ η]
  have heη : 16 * ε ≤ η := by
    dsimp only [ε]
    linarith only [min_le_right δ η]
  have hεδ : ε < δ := by linarith
  have hε₁ : ε < 1 := hεδ.trans hδ₁
  have hi : δ⁻¹ < ε⁻¹ := by
    rw [← one_div, ← one_div]
    apply (div_lt_div_iff₀ hδ hε).mpr
    simpa only [one_mul] using hεδ
  have hi₁ : 1 < ε⁻¹ := by
    rw [← one_div]
    apply (lt_div_iff₀ hε).mpr
    simpa only [one_mul] using hε₁
  let l := -(1 + δ⁻¹ + 3 / η)
  let u := -η / 2
  let v := -η / 4
  have hδinv : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hηinv : 0 < η⁻¹ := inv_pos.mpr hη
  refine ⟨η, δ, ε, l, u, v, ⟨hη, hη₀⟩, hη₁, ⟨hδ, hδ₁⟩, hδw,
    ⟨hε, hε₁⟩, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    dsimp only [u, v] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp only [splittingEnd, one_pow, mul_one, zero_sub]
    dsimp only [u]
    linarith
  · dsimp only [u, v]
    linarith
  · dsimp only [v]
    linarith
  · dsimp only [l]
    rw [div_eq_mul_inv]
    linarith
  · intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub] at ht
    dsimp only [l]
    rw [div_eq_mul_inv]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp only [splittingStart, one_pow, mul_one, zero_sub]
    dsimp only [l]
    simp only [div_eq_mul_inv]
    linarith

/-- The same selected tolerance controls the radius after unit normalization
`q = r⁻²`; it is independent of the point and of the heat coordinate. -/
theorem regularity_rescaled_radius_lt {ε η r ρ : ℝ}
    (hr : 0 < r) (hρ : ρ < ε * r) (hεη : ε ≤ η) :
    Real.sqrt ((r ^ 2)⁻¹) * ρ < η := by
  have hs : Real.sqrt ((r ^ 2)⁻¹) = r⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos hr]
  rw [hs]
  have hh := mul_lt_mul_of_pos_left hρ (inv_pos.mpr hr)
  have he : r⁻¹ * (ε * r) = ε := by field_simp
  exact (hh.trans_eq he).trans_le hεη

end RicciFlow.VolumeDichotomy
