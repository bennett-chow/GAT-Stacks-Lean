/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartOpen
import RicciFlow.Bamler.MetricFlow.Lemma923MapSliceExamples

/-!
# Non-vacuity of Claim 9.23.7

Examples for `Lemma923ChartOpen` (Bamler, *Compactness theory of the space of super Ricci flows*,
Inventiones 2023, proof of Lemma 9.23, Claim 9.23.7), with the conclusions used, on the
`0`-dimensional realization `pointRealization` of `Lemma923MapRealizationExamples` and its limit
maps (`pointRealization_exists_limitMap`, `Lemma923MapSliceExamples`).

- `pointRealization_isOpenEmbedding`: an extension of the limit maps exists
  (`LimitMap.exists_kernelExtension`); the space-time map `φ_∞` is an open embedding for the
  natural topology (Claim 9.23.7(a)), also on the carrier `ULift M'` in the shape of the field
  `RegularChart.isOpenEmbedding`; every slice map is an open embedding (Claim 9.23.7(b)); and the
  image of `φ_∞` is a neighbourhood of `x_∞`.
- `pointRealization_parabolicBall_subset_image`: the corrected openness step holds at the centre:
  small parabolic balls about `x_∞ = φ_∞(x', 0)` lie in the image of small product
  neighbourhoods.

In dimension `0` all distances vanish, so these examples show that the hypotheses of the results
are jointly satisfiable; they do not exercise the chart geometry.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

/-- **Claim 9.23.7 for `pointRealization`**: there are limit maps and an extension of them to the
whole window; the space-time map `φ_∞` is an open embedding for the natural topology, also on the
carrier `ULift M'` in the shape of the field `RegularChart.isOpenEmbedding`; every slice map is an
open embedding; and the image of `φ_∞` is a neighbourhood of `x_∞`. -/
theorem pointRealization_isOpenEmbedding :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
      IsOpenEmbedding X.toSpaceTime ∧
      IsOpenEmbedding (fun q : ULift.{0} pointRealization.spaceOpens ×
          Ioo pointRealization.lo pointRealization.hi =>
        (⟨⟨q.2, pointRealization.times_none q.2.2⟩, X.map q.2 q.2.2 ⟨q.1.down.1, q.1.down.2⟩⟩ :
          pointPair.flow.SpaceTime)) ∧
      (∀ w (hw : w ∈ Ioo pointRealization.lo pointRealization.hi),
        IsOpenEmbedding (X.map w hw)) ∧
      range X.toSpaceTime ∈ 𝓝 basePoint := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  exact ⟨Φ, Cs, X, X.isOpenEmbedding_toSpaceTime, X.isOpenEmbedding_ulift_spaceOpens,
    fun w hw => X.isOpenEmbedding_map hw, X.range_toSpaceTime_mem_nhds⟩

/-- **The corrected openness step for `pointRealization`**: for every `ε > 0`, all small parabolic
balls about `x_∞ = φ_∞(x', 0)` lie in the image under `φ_∞` of the product neighbourhood of radius
`ε`. -/
theorem pointRealization_parabolicBall_subset_image :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ≥0, 0 < r ∧ ∀ ρ : ℝ≥0, 0 < ρ → ρ ≤ r →
        ∀ hb : (basePoint.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ pointPair.times,
          pointPair.flow.parabolicBall
              (X.toSpaceTime (⟨⟨pointLimit.center, pointLimit.center_mem⟩,
                pointRealization.center_mem_space⟩, ⟨_, pointRealization.time_mem⟩)) ρ hb ⊆
            X.toSpaceTime '' {q | riemannianEDistOf (pointRealization.limitMetric basePoint.time)
              ⟨pointLimit.center, pointLimit.center_mem⟩ (q.1 : pointLimit.domain) <
                ENNReal.ofReal ε ∧ |(q.2 : ℝ) - basePoint.time| < ε} := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  exact ⟨Φ, Cs, X, fun ε hε => X.exists_parabolicBall_subset_image _ pointRealization.time_mem hε⟩

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
