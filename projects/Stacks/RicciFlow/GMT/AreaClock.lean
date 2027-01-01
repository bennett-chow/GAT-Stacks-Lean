/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The area clock for a flow of closed surfaces

Source page: `geometric-measure-theory/area-clock.html` ("How long can a smooth surface flow
last?"), the items `#theorem`, `#proof` and `#equality`.

For a smooth family of immersions `f_t` of a closed surface moving by mean curvature, the page
shows `A'(t) = -∫|H_t|² dA_t = -4W(f_t)`, with `A` the area on the parameter surface and `W` the
Willmore energy, and uses `W ≥ 4π`. Taking `A' = -4W` and `W ≥ 4π` as hypotheses on real functions:
* `A(t) = A(0) - 16πt - D(t)` with `D(t) = 4∫₀ᵗ (W - 4π)` (`area_identity`);
* `A(t) ≤ A(0) - 16πt` (`area_bound`);
* if `A > 0` on `[0, T)`, then `T ≤ A(0)/(16π)` (`lifetime_bound`);
* if `W > 4π` at one time in `[0, t₀]`, `t₀ > 0`, then `D(t₀) > 0` (`excess_pos`), which with
  `area_identity` gives the page's strict inequality `16πT ≤ A(0) - D(t₀) < A(0)` in the equality
  discussion.
Not proved here: the first variation formula, the inequality `W ≥ 4π` for closed immersed
surfaces, positivity of the area of an immersion, and the rigidity of the equality case.
-/

namespace RicciFlow.GMT.AreaClock

/-- **The area identity.** If `A' = -4W` on `[0, t]` with `W` continuous there, then
`A(t) = A(0) - 16πt - 4∫₀ᵗ (W - 4π)`: integrate `A'` and split `W = 4π + (W - 4π)`. -/
theorem area_identity : ∀ (A W : ℝ → ℝ) (t : ℝ), 0 ≤ t →
    ContinuousOn W (Set.Icc 0 t) → (∀ s ∈ Set.Icc 0 t, HasDerivAt A (-4 * W s) s) →
    A t = A 0 - 16 * Real.pi * t - 4 * ∫ s in (0 : ℝ)..t, (W s - 4 * Real.pi) := by
  intro A W t ht hW hA
  have hWi : IntervalIntegrable W MeasureTheory.volume 0 t :=
    (hW.mono (by rw [Set.uIcc_of_le ht])).intervalIntegrable
  have hftc : ∫ s in (0 : ℝ)..t, (-4 * W s) = A t - A 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hA s (by rwa [Set.uIcc_of_le ht] at hs)) (hWi.const_mul (-4))
  have hsub : ∫ s in (0 : ℝ)..t, (W s - 4 * Real.pi)
      = (∫ s in (0 : ℝ)..t, W s) - t * (4 * Real.pi) := by
    rw [intervalIntegral.integral_sub hWi intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hsub]
  linarith

/-- **The area bound.** If also `W ≥ 4π` on `[0, t]`, the excess integral is nonnegative and
`A(t) ≤ A(0) - 16πt`. -/
theorem area_bound : ∀ (A W : ℝ → ℝ) (t : ℝ), 0 ≤ t →
    ContinuousOn W (Set.Icc 0 t) → (∀ s ∈ Set.Icc 0 t, HasDerivAt A (-4 * W s) s) →
    (∀ s ∈ Set.Icc 0 t, 4 * Real.pi ≤ W s) → A t ≤ A 0 - 16 * Real.pi * t := by
  intro A W t ht hW hA hle
  rw [area_identity A W t ht hW hA]
  have : 0 ≤ ∫ s in (0 : ℝ)..t, (W s - 4 * Real.pi) :=
    intervalIntegral.integral_nonneg ht (fun s hs => by linarith [hle s hs])
  linarith

/-- **The lifetime bound.** If `A' = -4W`, `W ≥ 4π` with `W` continuous, and `A > 0` on
`[0, T)`, then `16πt < A(0)` for every `t ∈ [0, T)`, hence `T ≤ A(0)/(16π)`. -/
theorem lifetime_bound : ∀ (A W : ℝ → ℝ) (T : ℝ), 0 < T →
    ContinuousOn W (Set.Ico 0 T) → (∀ s ∈ Set.Ico 0 T, HasDerivAt A (-4 * W s) s) →
    (∀ s ∈ Set.Ico 0 T, 4 * Real.pi ≤ W s) → (∀ s ∈ Set.Ico 0 T, 0 < A s) →
    T ≤ A 0 / (16 * Real.pi) := by
  intro A W T hT hW hA hle hpos
  have hpi : 0 < 16 * Real.pi := by positivity
  have key : ∀ t ∈ Set.Ico 0 T, t < A 0 / (16 * Real.pi) := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have h1 := area_bound A W t ht.1 (hW.mono hsub) (fun s hs => hA s (hsub hs))
      (fun s hs => hle s (hsub hs))
    have h2 := hpos t ht
    rw [lt_div_iff₀ hpi]
    linarith
  by_contra hcon
  push Not at hcon
  have h0 : 0 ≤ A 0 / (16 * Real.pi) :=
    (div_pos (hpos 0 ⟨le_rfl, hT⟩) hpi).le
  exact lt_irrefl _ (key _ ⟨h0, hcon⟩)

/-- **A positive excess.** If `W` is continuous with `W ≥ 4π` on `[0, t₀]`, `t₀ > 0`, and
`W(t₁) > 4π` at one `t₁ ∈ [0, t₀]`, then `D(t₀) = 4∫₀^{t₀} (W - 4π) > 0`
(`intervalIntegral.integral_pos`). -/
theorem excess_pos : ∀ (W : ℝ → ℝ) (t₀ t₁ : ℝ), 0 < t₀ →
    ContinuousOn W (Set.Icc 0 t₀) → (∀ s ∈ Set.Icc 0 t₀, 4 * Real.pi ≤ W s) →
    t₁ ∈ Set.Icc 0 t₀ → 4 * Real.pi < W t₁ →
    0 < 4 * ∫ s in (0 : ℝ)..t₀, (W s - 4 * Real.pi) := by
  intro W t₀ t₁ ht₀ hW hle ht₁ hlt
  have : 0 < ∫ s in (0 : ℝ)..t₀, (W s - 4 * Real.pi) :=
    intervalIntegral.integral_pos ht₀ (hW.sub continuousOn_const)
      (fun s hs => by linarith [hle s (Set.Ioc_subset_Icc_self hs)])
      ⟨t₁, ht₁, by linarith⟩
  positivity

end RicciFlow.GMT.AreaClock
