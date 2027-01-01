/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapExtension
import RicciFlow.Bamler.MetricFlow.Lemma923MapKernelExamples

/-!
# Non-vacuity of Claim 9.23.5

Examples for `Lemma923MapExtension` (Bamler, *Compactness theory of the space of super Ricci
flows*, Inventiones 2023, proof of Lemma 9.23, Claim 9.23.5), with the conclusions used, on the
`0`-dimensional realization `pointRealization` of `Lemma923MapRealizationExamples` and its limit
maps (`pointRealization_exists_limitMap`, `Lemma923MapSliceExamples`).

- `pointRealization_extension`: an extension of the limit maps to the whole window exists
  (`LimitMap.exists_extension`); at the centre and the time `t(x_∞) = 0` it takes the value `x_∞`
  (Claim 9.23.5(c)), and every extension, for any constants, has the same maps (uniqueness).
- `pointRealization_hcenter`: Claim 9.23.5(b) from `t(x_∞) = 0` to every later time `w₂` of the
  window within the `δ` of the claim (whether or not `w₂ ∈ Q`), with all its hypotheses met; its
  conclusion gives every point of `X^∞_{w₂}` as a value of the extended map at `w₂`.
- `pointPair_setting_mono`: `Setting.mono` for the constant one-point sequence.

In dimension `0` all distances vanish, so these examples show that the hypotheses of the claim are
jointly satisfiable; they do not exercise the chart geometry.
-/

open Set Filter MeasureTheory Topology
open MeasureTheory.ProbabilityMeasure
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

/-- **Claim 9.23.5 for `pointRealization`**: there are limit maps and an extension of them to the
whole window, with (c) `φ_{∞,t(x_∞)}(x') = x_∞`, and any other extension, for any constants, has
the same maps at every time of the window. -/
theorem pointRealization_extension :
    ∃ Φ : LimitMap pointRealization, ∃ Cs δ : ℝ, 0 < Cs ∧ 0 < δ ∧ ∃ X : Extension Φ Cs δ,
      X.map (basePoint.time : ℝ) pointRealization.time_mem
          ⟨⟨pointLimit.center, pointLimit.center_mem⟩, pointRealization.center_mem_space⟩ =
        basePoint.point ∧
      ∀ (Cs' δ' : ℝ) (X' : Extension Φ Cs' δ') (w : ℝ)
        (hw : w ∈ Ioo pointRealization.lo pointRealization.hi), X'.map w hw = X.map w hw := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, δ, hCs, hδ, ⟨X⟩⟩ := Φ.exists_extension
  exact ⟨Φ, Cs, δ, hCs, hδ, X, X.center, fun _ _ X' w hw => X'.map_unique X w hw⟩

/-- **Claim 9.23.5(b) for `pointRealization`**, from the time `t(x_∞) = 0` and the centre to every
later time `w₂` of the window within the `δ` of the claim: every hypothesis is met (the closed
balls are compact in the one-point domain, `M'` is everything, and every point is an `H`-center),
and the conclusion gives every point of `X^∞_{w₂}` as a value of the extended map at `w₂`. -/
theorem pointRealization_hcenter :
    ∃ Φ : LimitMap pointRealization, ∃ Cs δ : ℝ, 0 < Cs ∧ 0 < δ ∧ ∃ X : Extension Φ Cs δ,
      ∀ w₂ (h₂ : w₂ ∈ Ioo pointRealization.lo pointRealization.hi), 0 ≤ w₂ → w₂ < δ →
        ∀ y₂ : pointPair.flow.Slice ⟨w₂, pointRealization.times_none h₂⟩,
          ∃ p₂, X.map w₂ h₂ p₂ = y₂ := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, δ, hCs, hδ, ⟨X⟩⟩ := Φ.exists_extension
  refine ⟨Φ, Cs, δ, hCs, hδ, X, fun w₂ h₂ hw₂ hδ₂ y₂ => ?_⟩
  have h₁ : (0 : ℝ) ∈ Ioo pointRealization.lo pointRealization.hi :=
    show (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) by norm_num
  obtain ⟨p₂, hp₂, -⟩ := X.hcenter 0 h₁ w₂ h₂ hw₂ (by linarith)
    ⟨⟨pointLimit.center, pointLimit.center_mem⟩, pointRealization.center_mem_space⟩
    (Set.subsingleton_of_subsingleton.isCompact) (subset_univ _) y₂
    (pointPair_isHCenter 0 _ _ _ _ _)
  exact ⟨p₂, hp₂⟩

/-- `Setting.mono` for the constant one-point sequence: its standing assumptions hold with the
concentration constant `1`. -/
theorem pointPair_setting_mono :
    Setting (fun _ : Option ℕ => pointPair) pointCorrespondence univ 1 :=
  pointPair_setting.mono zero_le_one

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
