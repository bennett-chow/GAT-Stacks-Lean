/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofConsumers
import RicciFlow.Bamler.MetricFlow.FlowBoxMapExamples

/-!
# Checks of the proof of `UnscathedChartRealizationK`

Companion of `RicciFlow.Bamler.MetricFlow.FlowBoxDistance`, `…ChartRealizationProof` and
`…ChartRealizationProofConsumers`.

- On the shrinking round sphere (`sphereFlow`): the flow-box regular chart over the slice ball
  `B(x, A)` of the slice manifold of dimension `2`, with time interval all of `I = (-∞, 0)`, is
  built explicitly (`sphereFlowBoxChart`); it is a chart over `P(x; A, -T⁻, T⁺)` for every
  `A > 0` and all `T⁻`, `T⁺` (`isChartOver_sphereFlowBoxChart`), and step (3) of the reduction
  (`IsChartOver.sliceVolume_le`), the bridge to Lemma 9.19(a) (`IsChartOver.kernelSpeed`) and the
  admissibility of the bottom times (`IsChartOver.mem_openTimes_of_lt`) are read off it. Its
  dimension, carrier, interval and metric are those of the flow box.
- `unscathedChartRealizationK` applied on the sphere, and the hypothesis-free consumers
  (`chartRealizationK`, the kernel-speed bridges) as abstract consumers.
-/

open Set Filter Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.SmoothFlow.ShrinkingRoundSphere

/-- The Ricci flow spacetime `R` of the regular part of `sphereFlow`, in this file. -/
local notation "𝓡ₛ" =>
  sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow

/-- The point `x` of the regular part of `sphereFlow` as a point of the slice manifold of
dimension `2` at its time. -/
def sliceManifoldPoint (x : sphereFlow.regularPart) :
    SliceManifold sphereFlow ((x : sphereFlow.SpaceTime).time : ℝ) 2 :=
  ⟨x, rfl, sphereChart, rfl, mem_range_sphereChart x⟩

/-- Every point of the slice manifold of `sphereFlow` survives on all of `I = (-∞, 0)`. -/
theorem Iio_subset_survivalTimes_sphereFlow (z : sphereFlow.regularPart) :
    Iio 0 ⊆ (𝓡ₛ).survivalTimes z :=
  fun _ hr => mem_survivalTimes_sphereFlow z hr

/-- **The flow-box regular chart of the sphere over the slice ball `B(x, A)`**: carrier the open
set `B(x, A)` of the slice manifold of dimension `2` at `t(x)`, time interval `I = (-∞, 0)`,
metrics the flow-box metrics and slice maps the flow-box slices. -/
def sphereFlowBoxChart (x : sphereFlow.regularPart) (A : ℝ) : sphereFlow.RegularChart :=
  RegularChart.flowBox ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow
    (SliceManifold.sliceBallOpens ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow 2 x A)
    ordConnected_Iio subset_rfl (fun _ _ => self_mem_nhdsWithin)
    fun _ _ => Iio_subset_survivalTimes_sphereFlow _

/-- The flow-box chart of the sphere has dimension `2` and time interval `(-∞, 0)`, and its
metric is the flow-box metric. -/
example (x : sphereFlow.regularPart) (A : ℝ) :
    (sphereFlowBoxChart x A).dim = 2 ∧ (sphereFlowBoxChart x A).times = Iio 0 ∧
      (sphereFlowBoxChart x A).metric = SliceManifold.flowBoxMetric ordConnected_Iio
        nontrivial_Iio_zero compatible_sphereFlow
        (SliceManifold.sliceBallOpens ordConnected_Iio nontrivial_Iio_zero
          compatible_sphereFlow 2 x A) :=
  ⟨rfl, rfl, rfl⟩

/-- **The flow-box chart of the sphere is a chart over `P(x; A, -T⁻, T⁺)`** at the point `x` of
its carrier, for every `A > 0` and all `T⁻`, `T⁺` (`RegularChart.isChartOver_flowBox` with the
interval `(-∞, 0)` and `isUnscathed_sphereFlow`). -/
theorem isChartOver_sphereFlowBoxChart (x : sphereFlow.regularPart) {A : ℝ} (hA : 0 < A)
    (Tm Tp : ℝ) :
    (sphereFlowBoxChart x A).IsChartOver ordConnected_Iio nontrivial_Iio_zero
      compatible_sphereFlow
      ⟨sliceManifoldPoint x, SliceManifold.mem_sliceBallOpens_self ordConnected_Iio
        nontrivial_Iio_zero compatible_sphereFlow rfl hA⟩ x A Tm Tp :=
  RegularChart.isChartOver_flowBox ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow x
    hA (isUnscathed_sphereFlow x A Tm Tp) ordConnected_Iio subset_rfl
    (fun _ _ => self_mem_nhdsWithin) (x : sphereFlow.SpaceTime).time.2 self_mem_nhdsWithin
    inter_subset_right (fun z _ => Iio_subset_survivalTimes_sphereFlow z) rfl

/-- **Step (3) on the flow-box chart of the sphere**: the slice volume of the spacetime ball
`B(x, A)` of `R` at `t(x)` is at most the flow-box volume of the chart ball of radius `A` about
`x`. -/
example (x : sphereFlow.regularPart) {A : ℝ} (hA : 0 < A) :
    (𝓡ₛ).sliceVolume ((x : sphereFlow.SpaceTime).time : ℝ) ((𝓡ₛ).sliceBall x A) ≤
      riemannianVolumeMeasure (𝓡 (sphereFlowBoxChart x A).dim) (sphereFlowBoxChart x A).Carrier
        ((sphereFlowBoxChart x A).metric (x : sphereFlow.SpaceTime).time)
        (riemannianBallOf ((sphereFlowBoxChart x A).metric (x : sphereFlow.SpaceTime).time)
          ⟨sliceManifoldPoint x, SliceManifold.mem_sliceBallOpens_self ordConnected_Iio
            nontrivial_Iio_zero compatible_sphereFlow rfl hA⟩ A) :=
  (isChartOver_sphereFlowBoxChart x hA 0 0).sliceVolume_le

/-- **Admissible bottom times on the flow-box chart of the sphere**: every `t₁ < 0` with
`t(x) - T⁻ < t₁ ≤ t(x)` lies in the relative interior of the chart interval. -/
example (x : sphereFlow.regularPart) {A : ℝ} (hA : 0 < A) {Tm : ℝ} {t₁ : ℝ} (ht₁ : t₁ < 0)
    (hlo : ((x : sphereFlow.SpaceTime).time : ℝ) - Tm < t₁)
    (hhi : t₁ ≤ (x : sphereFlow.SpaceTime).time) :
    t₁ ∈ (sphereFlowBoxChart x A).openTimes :=
  (isChartOver_sphereFlowBoxChart x hA Tm 0).mem_openTimes_of_lt le_rfl ht₁ hlo hhi

/-- **The bridge to Lemma 9.19(a) on the flow-box chart of the sphere**: for `t₁ ≤ t(x)`,
`|Rm| ≤ r⁻²` on `P(x; r, -(t(x) - t₁))` in `R` and `t(x) - t₁ ≤ A r²`, the flow-box chart over
`B(x, r)` has `t₁` as a chart time and satisfies the curvature hypothesis of
`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt` at scale `r/2`. -/
example (x : sphereFlow.regularPart) {r A : ℝ} (hr : 0 < r) (t₁ : Iio (0 : ℝ))
    (h₁₂ : t₁ ≤ (x : sphereFlow.SpaceTime).time)
    (hRm : (𝓡ₛ).RmBoundedOn ((𝓡ₛ).parabolicNbhd x r ((x : sphereFlow.SpaceTime).time - t₁) 0)
      (r ^ 2)⁻¹)
    (hA : ((x : sphereFlow.SpaceTime).time : ℝ) - t₁ ≤ A * r ^ 2) :
    (t₁ : ℝ) ∈ (sphereFlowBoxChart x r).times ∧
      ∀ z ∈ StdParabolic.parabolicNbhd (sphereFlowBoxChart x r).metric
          ⟨sliceManifoldPoint x, SliceManifold.mem_sliceBallOpens_self ordConnected_Iio
            nontrivial_Iio_zero compatible_sphereFlow rfl hr⟩
          (x : sphereFlow.SpaceTime).time (r / 2) (-(((x : sphereFlow.SpaceTime).time : ℝ) - t₁)),
        curvDerivNorm 0 ((sphereFlowBoxChart x r).metric z.1) z.2 ≤ ((r / 2) ^ 2)⁻¹ := by
  obtain ⟨h₁, -, h, -⟩ := (isChartOver_sphereFlowBoxChart x hr
    ((x : sphereFlow.SpaceTime).time - t₁ + 1) 0).kernelSpeed hr t₁ h₁₂ (by linarith) hRm hA
  exact ⟨h₁, h⟩

/-- **`unscathedChartRealizationK` on the sphere**: every unscathed `P(x; A, -T⁻, T⁺)`, `A > 0`,
of `sphereFlow` carries a chart over it. -/
example (x : sphereFlow.regularPart) {A : ℝ} (hA : 0 < A) (Tm Tp : ℝ) :
    ∃ (ψ : sphereFlow.RegularChart) (y : ψ.Carrier),
      ψ.IsChartOver ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow y x A Tm Tp :=
  unscathedChartRealizationK sphereFlow ordConnected_Iio nontrivial_Iio_zero
    compatible_sphereFlow x A Tm Tp hA (isUnscathed_sphereFlow x A Tm Tp)

end Bamler.SmoothFlow.ShrinkingRoundSphere

namespace Bamler.MetricFlow

/-- **The hypothesis-free chart realization as a consumer**: the named statement of IC-32. -/
example : SmoothConvergence.ChartRealizationK.{0, 0} :=
  SmoothConvergence.chartRealizationK

/-- **The proved statement in the reduced form**: the chart over every unscathed
`P(x; A, -T⁻, T⁺)` with `A > 0` and `T⁻, T⁺ ≥ 0`, as an application of
`RegularChart.exists_isChartOver_of_isUnscathed` to an abstract flow. -/
example {I : Set ℝ} (F : MetricFlow.{0} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.regularPart) {A Tm Tp : ℝ} (hA : 0 < A) (hm : 0 ≤ Tm) (hp : 0 ≤ Tp)
    (h : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x A Tm Tp) :
    ∃ (ψ : F.RegularChart) (y : ψ.Carrier), ψ.IsChartOver hI hIn hcompat y x A Tm Tp :=
  RegularChart.exists_isChartOver_of_isUnscathed hI hIn hcompat x hA hm hp h

/-- **The kernel-speed bridge at the exact window as a consumer**: from an unscathed
`P(x; r, -(t(x) - t₁))`, a chart admissible at `t₁` with the hypotheses of Lemma 9.19(a) at scale
`r/2`. -/
example {I : Set ℝ} (F : MetricFlow.{0} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.regularPart) {r A : ℝ} (hr : 0 < r) (t₁ : I) (h₁₂ : t₁ ≤ (x : F.SpaceTime).time)
    (hunsc : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x r
      ((x : F.SpaceTime).time - t₁) 0)
    (hRm : (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
      ((F.regularPartSpacetime hI hIn hcompat).parabolicNbhd x r
        ((x : F.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹)
    (hA : ((x : F.SpaceTime).time : ℝ) - t₁ ≤ A * r ^ 2) :
    ∃ (ψ : F.RegularChart) (_ : ψ.Carrier), (t₁ : ℝ) ∈ ψ.openTimes := by
  obtain ⟨ψ, p, -, -, -, h, -⟩ := RegularChart.exists_kernelSpeedChart_mem_openTimes_of_unscathed
    F hI hIn hcompat x hr hunsc t₁ h₁₂ (sub_sub_cancel _ _).le hRm hA
  exact ⟨ψ, p, h⟩

end Bamler.MetricFlow

end
