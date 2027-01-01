/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugateMeasure
import RicciFlow.Bamler.MetricFlow.RegularChartMeasureExamples

/-!
# Examples: the conjugate heat density on the regular part and flow-box reads

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definition 9.11
(5) and Theorem 9.12(d). Non-vacuity of `FlowBoxConjugateMeasure`:

- every regular chart, read through itself (`RegularChart.flowBoxLocalRep_self`, `θ = id`),
  satisfies the hypotheses of `comap_eq_withDensity_flowBoxRead` over its relatively open times,
  and the headline re-derives the chart's own density identity there;
- concretely, on the `0`-dimensional chart `onePointChart` of the one-point flow over `ℝ`, the
  backward kernel flow of the point at time `0` over the right-open interval `(-∞, 0)` satisfies
  the flow-box identity at every time `t < 0`, its density is nonnegative, and its chart
  representation solves the conjugate heat equation on `[-2, -1]`.
-/

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

attribute [local instance] borelOf

section AnyChart

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **Every regular chart is a flow-box pre-chart for the headline.** Read through itself
(`θ = id`), a regular chart `φ` satisfies the hypotheses of `comap_eq_withDensity_flowBoxRead`
over every right-open interval `J ⊆ openTimes φ`, which then gives `φ`'s own identity
`φ_t^* μ_t = v(φ_t(·)) dg'_t` at every `t ∈ J`. -/
example (φ : F.RegularChart) {J : Set ℝ} (hJ : J ⊆ φ.openTimes) (hJc : J.OrdConnected)
    (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t)
    (μ : (F.restrict (hJ.trans (φ.openTimes_subset.trans φ.times_subset))).ConjugateHeatFlow)
    {t : ℝ} (ht : t ∈ J) :
    Measure.comap (φ.slice ⟨t, φ.openTimes_subset (hJ ht)⟩) (μ.probability ⟨t, ht⟩).toMeasure =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity fun y =>
        ENNReal.ofReal (regularPartConjugateDensity _ hJc μ
          (φ.toSpaceTime (y, ⟨t, φ.openTimes_subset (hJ ht)⟩))) :=
  comap_eq_withDensity_flowBoxRead (fun r _ y => φ.flowBoxLocalRep_self y r)
    (fun _ => φ.injective_slice _) hJ hJc hJr μ ht

end AnyChart

section OnePoint

/-- The negative times are relatively open times of `onePointChart`. -/
private theorem Iio_subset_openTimes_onePointChart : Iio (0 : ℝ) ⊆ onePointChart.openTimes :=
  fun _ _ => ⟨mem_univ _, univ_mem⟩

/-- The negative times form a right-open interval. -/
private theorem exists_gt_mem_Iio_zero : ∀ s ∈ Iio (0 : ℝ), ∃ t ∈ Iio (0 : ℝ), s < t :=
  fun s hs => ⟨s / 2, show s / 2 < 0 by linarith [mem_Iio.1 hs],
    by linarith [mem_Iio.1 hs]⟩

/-- The backward kernel flow of the point of the one-point flow at time `0`, over `(-∞, 0)`. -/
private def onePointKernelFlow :
    ((onePoint (univ : Set ℝ)).restrict (Iio_subset_openTimes_onePointChart.trans
      (onePointChart.openTimes_subset.trans onePointChart.times_subset))).ConjugateHeatFlow :=
  kernelFlowFrom (onePoint (univ : Set ℝ)) ⟨0, mem_univ 0⟩ PUnit.unit _ fun _ hs => le_of_lt hs

/-- **Non-vacuity on a concrete chart: the flow-box identity at every time.** On the
`0`-dimensional chart `onePointChart` over `ℝ`, read through itself, the backward kernel flow of
the point at time `0` pulls back to `v dg'_t` at every time `t < 0`. -/
example {t : ℝ} (ht : t < 0) :
    Measure.comap (onePointChart.slice ⟨t, trivial⟩)
        (onePointKernelFlow.probability ⟨t, ht⟩).toMeasure =
      (riemannianVolumeMeasure (𝓡 onePointChart.dim) onePointChart.Carrier
        (onePointChart.metric t)).withDensity fun y => ENNReal.ofReal
          (regularPartConjugateDensity _ ordConnected_Iio onePointKernelFlow
            (onePointChart.toSpaceTime (y, ⟨t, trivial⟩))) :=
  comap_eq_withDensity_flowBoxRead (fun r _ y => onePointChart.flowBoxLocalRep_self y r)
    (fun _ => onePointChart.injective_slice _) Iio_subset_openTimes_onePointChart
    ordConnected_Iio exists_gt_mem_Iio_zero onePointKernelFlow ht

/-- **Non-vacuity of nonnegativity**: the density of the kernel flow on the one-point flow is
nonnegative everywhere. -/
example (z : (onePoint (univ : Set ℝ)).SpaceTime) :
    0 ≤ regularPartConjugateDensity _ ordConnected_Iio onePointKernelFlow z :=
  regularPartConjugateDensity_nonneg _ _ _ exists_gt_mem_Iio_zero z

open scoped Classical in
/-- **Non-vacuity of the chart equation**: the chart representation of the density of the
kernel flow in `onePointChart` solves the conjugate heat equation on `[-2, -1]`, with the later
time `-1/2`. -/
example : IsConjugateHeatOn onePointChart.metric (-2) (-1) (fun r p =>
    if hr : r ∈ onePointChart.times then
      regularPartConjugateDensity _ ordConnected_Iio onePointKernelFlow
        (onePointChart.toSpaceTime (p, ⟨r, hr⟩))
    else 0) :=
  isConjugateHeatOn_regularPartConjugateDensity _ _ _ onePointChart (-2) (-1)
    (by norm_num) (Iio_subset_openTimes_onePointChart (by norm_num)) (by norm_num)
    (Iio_subset_openTimes_onePointChart (by norm_num))
    ⟨-1 / 2, by norm_num, Iio_subset_openTimes_onePointChart (by norm_num), by norm_num⟩
    (by norm_num)

end OnePoint

end Bamler.MetricFlow

end
