/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealization
import RicciFlow.Bamler.Spacetime.RegularPartUnconditionalExamples

/-!
# Checks of the chart realization reduction

Companion of `RicciFlow.Bamler.MetricFlow.ChartRealization`.

- `isChartOver_sphereChart`: on the metric flow of the shrinking round 2-sphere (`sphereFlow`,
  journal Theorem 3.36), the identity chart is a chart over every parabolic neighbourhood
  `P(x; A, -T⁻, T⁺)` of every point. So the conclusion of `UnscathedChartRealizationK` holds on
  this flow for all data, unscathed or not (`exists_isChartOver_sphereFlow`). The covering
  clause uses `edist_le_sliceEDist_regularPartSpacetime` and `d_t = d_{g(t)}` on this flow.
- `isUnscathed_sphereFlow`: every parabolic neighbourhood `P(x; A, -T⁻, T⁺)` of this flow is
  unscathed in `R` (ported from R-CRK's review of IC-43, advisory A2). With it,
  `isUnscathed_and_exists_isChartOver_sphereFlow`: the hypotheses and the conclusion of
  `UnscathedChartRealizationK`, with the open window of R-CRK's fix RF-1, both hold on this flow.
- `sliceVolume_sliceBall_le_sphereFlow`: step (3) of the reduction on this flow, the slice volume
  of the spacetime ball `B(x, A)` of `R` is at most the `g(t)`-volume of `B_{g(t)}(x, A)`.
- A consumer of the per-chart bridge to Lemma 9.19(a) on the identity chart of this flow: only the
  curvature bound in the spacetime `R` remains a hypothesis.
- The reduction `chartRealizationK_of_unscathedChartRealization` and the corollary
  `Witness.exists_localFlowLimit_of_unscathedChartRealization` as consumers.
-/

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.SmoothFlow.ShrinkingRoundSphere

/-- **Claim 9.12.1 on the shrinking round sphere**: the restricted regular charts of `sphereFlow`
are pairwise compatible (time independence of slice transitions). -/
theorem compatible_sphereFlow (φ ψ : sphereFlow.RegularChart) :
    φ.toRegularPartChart.Compatible ψ.toRegularPartChart :=
  RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
    transitionsTimeIndependent_sphereFlow φ ψ

/-- **The conclusion of `UnscathedChartRealizationK` on the shrinking round sphere.** For every
point `x` of `sphereFlow` and all `A`, `T⁻`, `T⁺`, the identity chart is a chart over
`P(x; A, -T⁻, T⁺)` at the chart point `x` itself: its interval is all of `(-∞, 0)`, the sphere is
compact, and the spacetime ball `B(x, A)` of `R` lies in `B_{g(t)}(x, A)` because
`d_{g(t)} = d_t ≤ d_{g_t}` (`edist_le_sliceEDist_regularPartSpacetime`). -/
theorem isChartOver_sphereChart (x : sphereFlow.regularPart) (A Tm Tp : ℝ) :
    sphereChart.IsChartOver ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow
      (x : sphereFlow.SpaceTime).point x A Tm Tp where
  time_mem := (x : sphereFlow.SpaceTime).time.2
  apply_eq := rfl
  nhdsWithin_time := self_mem_nhdsWithin
  window := inter_subset_right
  isCompact_closure _ _ := by
    have : CompactSpace sphereChart.Carrier := inferInstanceAs (CompactSpace S2)
    exact isClosed_closure.isCompact
  cover := by
    obtain ⟨⟨t, p⟩, hx⟩ := x
    rintro ⟨⟨s, c⟩, hz⟩ ⟨hs, hd⟩
    obtain rfl : s = t := Subtype.ext hs
    refine ⟨c, ?_, rfl⟩
    have h := edist_le_sliceEDist_regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero
      compatible_sphereFlow p c hx hz
    rw [(regularSliceEDist_sphereFlow _ p c).2] at h
    exact h.trans_lt hd

/-- **`UnscathedChartRealizationK` restricted to the shrinking round sphere**: every parabolic
neighbourhood of every point of `sphereFlow` (in particular every unscathed one) carries a regular
chart over it. -/
theorem exists_isChartOver_sphereFlow (x : sphereFlow.regularPart) (A Tm Tp : ℝ) :
    ∃ (ψ : sphereFlow.RegularChart) (y : ψ.Carrier),
      ψ.IsChartOver ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow y x A Tm Tp :=
  ⟨sphereChart, _, isChartOver_sphereChart x A Tm Tp⟩

/-- The Ricci flow spacetime `R` of the regular part of `sphereFlow`, in this file. -/
local notation "𝓡ₛ" =>
  sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow

/-- **Every parabolic neighbourhood of the shrinking round sphere is unscathed** (advisory A2 of
R-CRK's review of IC-43; the proof is R-CRK's consumer `RCRK.isUnscathed_sphereFlow`). For every
point `x` of `sphereFlow` and all `A`, `T⁻`, `T⁺`, `P(x; A, -T⁻, T⁺)` is unscathed in `R`: the
slice `R_t` is compact, as a closed subset of the image of the sphere under the identity chart,
and the identity chart carries the worldline of every point over all of `(-∞, 0)`. -/
theorem isUnscathed_sphereFlow (x : sphereFlow.regularPart) (A Tm Tp : ℝ) :
    (𝓡ₛ).IsUnscathed x A Tm Tp := by
  refine ⟨?_, ?_⟩
  · have hsub : (𝓡ₛ).slice ((𝓡ₛ).time x) ⊆ range (fun q : S2 =>
        sphereChart.toRegularPartChart
          (q, ⟨_, mem_openTimes_sphereChart (x : sphereFlow.SpaceTime).time⟩)) := by
      rintro ⟨⟨s, q⟩, hz⟩ hs
      obtain rfl : s = (x : sphereFlow.SpaceTime).time := Subtype.ext hs
      exact ⟨q, Subtype.ext rfl⟩
    have : CompactSpace S2 := inferInstance
    have hcont : Continuous (fun q : S2 => sphereChart.toRegularPartChart
        (q, ⟨_, mem_openTimes_sphereChart (x : sphereFlow.SpaceTime).time⟩)) :=
      sphereChart.toRegularPartChart.continuous.comp (Continuous.prodMk_left _)
    have hcpt : IsCompact ((𝓡ₛ).slice ((𝓡ₛ).time x)) :=
      (isCompact_range hcont).of_isClosed_subset ((𝓡ₛ).isClosed_slice _) hsub
    have : CompactSpace ((𝓡ₛ).slice ((𝓡ₛ).time x)) := isCompact_iff_compactSpace.1 hcpt
    exact isClosed_closure.isCompact
  · rintro ⟨⟨ty, q⟩, hz⟩ _ s hs
    have ht : (ty : ℝ) ∈ sphereChart.toRegularPartChart.times := mem_openTimes_sphereChart ty
    have hs' : s ∈ sphereChart.toRegularPartChart.times := ⟨hs.2, self_mem_nhdsWithin⟩
    have hseg : uIcc (ty : ℝ) s ⊆ sphereChart.toRegularPartChart.times := fun r hr =>
      ⟨ordConnected_Iio.uIcc_subset ty.2 hs.2 hr, self_mem_nhdsWithin⟩
    exact ⟨_, RicciFlowSpacetime.survivesTo_chart (𝓢 := 𝓡ₛ) ⟨sphereChart, rfl⟩ q ht hs' hseg⟩

/-- **`UnscathedChartRealizationK` on the shrinking round sphere: hypotheses and conclusion**
(advisory A2 of R-CRK's review of IC-43, after R-CRK's `RCRK.unscathed_and_chartOver_sphereFlow`).
For every point `x` of `sphereFlow` and all `A`, `T⁻`, `T⁺`, the parabolic neighbourhood
`P(x; A, -T⁻, T⁺)` is unscathed in `R` and carries a regular chart over it, with the open window
of R-CRK's fix RF-1. So both sides of the corrected statement are non-vacuous on this flow. -/
theorem isUnscathed_and_exists_isChartOver_sphereFlow (x : sphereFlow.regularPart)
    (A Tm Tp : ℝ) :
    (𝓡ₛ).IsUnscathed x A Tm Tp ∧ ∃ (ψ : sphereFlow.RegularChart) (y : ψ.Carrier),
      ψ.IsChartOver ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow y x A Tm Tp :=
  ⟨isUnscathed_sphereFlow x A Tm Tp, exists_isChartOver_sphereFlow x A Tm Tp⟩

/-- **Step (3) on the shrinking round sphere**: the slice volume of the spacetime ball `B(x, A)`
of `R` at `t = t(x)` is at most the `g(t)`-volume of the ball `B_{g(t)}(x, A)`. -/
theorem sliceVolume_sliceBall_le_sphereFlow (x : sphereFlow.regularPart) (A : ℝ) :
    (sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero
        compatible_sphereFlow).sliceVolume ((x : sphereFlow.SpaceTime).time : ℝ)
        ((sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero
          compatible_sphereFlow).sliceBall x A) ≤
      riemannianVolumeMeasure (𝓡 2) S2 (flow (x : sphereFlow.SpaceTime).time)
        (riemannianBallOf (flow (x : sphereFlow.SpaceTime).time)
          ((x : sphereFlow.SpaceTime).point : S2) A) :=
  (isChartOver_sphereChart x A 0 0).sliceVolume_le

/-- **The per-chart bridge to Lemma 9.19(a) on the identity chart of the shrinking sphere**: for
`t₁ ≤ t(x)`, `|Rm| ≤ r⁻²` on `P(x; r, -(t(x) - t₁))` in `R` and `t(x) - t₁ ≤ A r²`, the identity
chart satisfies the curvature hypothesis of
`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt` at scale `r/2`. -/
example (x : sphereFlow.regularPart) {r A : ℝ} (hr : 0 < r) (t₁ : Iio (0 : ℝ))
    (h₁₂ : t₁ ≤ (x : sphereFlow.SpaceTime).time)
    (hRm : (sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero
        compatible_sphereFlow).RmBoundedOn
      ((sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero
        compatible_sphereFlow).parabolicNbhd x r ((x : sphereFlow.SpaceTime).time - t₁) 0)
      (r ^ 2)⁻¹)
    (hA : ((x : sphereFlow.SpaceTime).time : ℝ) - t₁ ≤ A * r ^ 2) :
    ∀ z ∈ StdParabolic.parabolicNbhd sphereChart.metric (x : sphereFlow.SpaceTime).point
        (x : sphereFlow.SpaceTime).time (r / 2) (-(((x : sphereFlow.SpaceTime).time : ℝ) - t₁)),
      curvDerivNorm 0 (sphereChart.metric z.1) z.2 ≤ ((r / 2) ^ 2)⁻¹ := by
  obtain ⟨-, -, h, -⟩ := (isChartOver_sphereChart x r
    ((x : sphereFlow.SpaceTime).time - t₁ + 1) 0).kernelSpeed hr t₁ h₁₂ (by linarith) hRm hA
  exact h

end Bamler.SmoothFlow.ShrinkingRoundSphere

namespace Bamler.MetricFlow.SmoothConvergence

/-- **The reduction as a consumer**: the reduced statement gives the chart realization of
Definition 9.20 used by IC-32. -/
example (hK : UnscathedChartRealizationK.{0}) : ChartRealizationK.{0, 0} :=
  chartRealizationK_of_unscathedChartRealization hK

end Bamler.MetricFlow.SmoothConvergence

end
