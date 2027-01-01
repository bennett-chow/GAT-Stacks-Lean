/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SliceManifoldBridge
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import RicciFlow.Bamler.MetricFlow.SliceMetricDistance
import RicciFlow.Bamler.MetricFlow.HeatFlowCrossRestrict
import RicciFlow.Bamler.MetricFlow.HeatGaussianProfile
import RicciFlow.Bamler.MetricFlow.ChartRealizationExamples
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountableExamples

/-!
# Checks of the flow-box prerequisites

Companion of `SliceManifoldBridge`, `SliceMetricDistance`, `SliceMeasurableEmbedding` and
`HeatFlowCrossRestrict` (lanes FB-4, FB-6, FB-8 and FB-7 of the flow-box plan).

- **Shrinking round sphere** (`sphereFlow`). Every slice ball of the regular-part spacetime lies in
  the `2`-dimensional slice manifold of its time (FB-4); the inclusion `SliceManifold.toSlice` of
  the slice manifold into the slice `X_t` is an open embedding and a measurable embedding (FB-6,
  FB-8); slice maps of the identity chart are measurable embeddings at every time (FB-8); the
  constant heat flow cross-restricts to subintervals with the same values (FB-7).
- **Isolated-time flow** (`isolatedTimeFlow`, the slice `ℝ` over the single time `0`, which is not
  a left-accumulation time of `{0}`). The slice maps of the charts `isolatedTimeChart a` are
  measurable embeddings at the time `0`, a case outside `RegularChart.measurableEmbedding_slice`
  (FB-8, decision D4). The inclusion `SliceManifold.toSlice` in dimension `0` is not an open
  embedding: the slice manifold is discrete and `ℝ` is not. So the left-accumulation hypothesis of
  `SliceManifold.isOpenEmbedding_toSlice` cannot be dropped.
- **Abstract consumers** on an arbitrary metric flow, one or more for each lane: the hypothesis
  `IsChartOver` puts the slice ball in one slice manifold, and the chart slice map of IC-49 is an
  open embedding (FB-4); the distance `d_t` is eventually the Riemannian distance of the slice
  metric, and open sets of a positive-dimensional slice manifold are open in `X_t` (FB-6); chart
  images carry the mass of the density at every chart time, and Borel sets of the slice manifold
  have Borel images in `X_t` (FB-8); cross-restricted (conjugate) heat flows feed the chart-wise
  forms of journal Theorem 9.12(c), (d) on a subinterval (FB-7); the conjugate heat kernel
  cross-restricts with the same measures.
-/

open Set Filter Topology Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Geometry RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow.SliceManifoldBridgeExamples

universe u

section Sphere

open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere

/-- **FB-4 on the shrinking round sphere**: every slice ball `B(x, A)` of the regular-part
spacetime lies in the `2`-dimensional slice manifold of the time of `x` (through the identity
chart, which is a chart over every parabolic neighbourhood). -/
example (x : sphereFlow.regularPart) (A : ℝ) :
    (sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero
        compatible_sphereFlow).sliceBall x A ⊆
      range (SliceManifold.val :
        SliceManifold sphereFlow ((x : sphereFlow.SpaceTime).time : ℝ) 2 →
          sphereFlow.regularPart) :=
  SliceManifold.sliceBall_subset_range_val ordConnected_Iio nontrivial_Iio_zero
    compatible_sphereFlow A sphereChart (isChartOver_sphereChart x A 0 0).time_mem
    (isChartOver_sphereChart x A 0 0).apply_eq

/-- **FB-6 on the shrinking round sphere**: the inclusion of the `2`-dimensional slice manifold
into the slice `X_t` is an open embedding at every time `t < 0`. -/
example (t : Iio (0 : ℝ)) :
    IsOpenEmbedding (SliceManifold.toSlice (F := sphereFlow) (n := 2) t.2) :=
  SliceManifold.isOpenEmbedding_toSlice_of_ne_zero t.2 two_ne_zero

section Measurable

attribute [local instance] borelOf

/-- **FB-8 on the shrinking round sphere**: the inclusion of the `2`-dimensional slice manifold
into the slice `X_t` is a measurable embedding at every time `t < 0` (the hypotheses
`I.OrdConnected`, `I.Nontrivial` hold for `I = (-∞, 0)`). -/
example (t : Iio (0 : ℝ)) :
    MeasurableEmbedding (SliceManifold.toSlice (F := sphereFlow) (n := 2) t.2) :=
  SliceManifold.measurableEmbedding_toSlice ordConnected_Iio nontrivial_Iio_zero t.2

/-- **FB-8 on the shrinking round sphere, chart form**: the slice maps of the identity chart are
measurable embeddings at every time `t < 0`. -/
example (t : Iio (0 : ℝ)) : MeasurableEmbedding (sphereChart.slice ⟨t, t.2⟩) :=
  sphereChart.measurableEmbedding_slice_of_sigmaCompact t.2

end Measurable

/-- **FB-7 on the shrinking round sphere**: the constant heat flow, restricted to `(-∞, -1)` and
then cross-restricted to `[-3, -2]`, has the constant value. -/
example (s : Icc (-3 : ℝ) (-2))
    (y : (sphereFlow.restrict
      ((fun _ hr => lt_of_le_of_lt hr.2 (by norm_num)) : Icc (-3 : ℝ) (-2) ⊆ Iio 0)).Slice s) :
    (((HeatFlow.const sphereFlow 1).restrict sphereFlow
        (Iio_subset_Iio (by norm_num) : Iio (-1 : ℝ) ⊆ Iio 0)).crossRestrict
        ((fun _ hr => lt_of_le_of_lt hr.2 (by norm_num)) : Icc (-3 : ℝ) (-2) ⊆ Iio 0)
        ((fun _ hr => lt_of_le_of_lt hr.2 (by norm_num)) : Icc (-3 : ℝ) (-2) ⊆ Iio (-1))).value
        s y = 1 :=
  rfl

end Sphere

section IsolatedTime

/-- The regular point `(0, 0)` of the isolated-time flow. -/
private def isolatedTimePoint : isolatedTimeFlow.regularPart :=
  ⟨⟨⟨0, mem_singleton 0⟩, (0 : ℝ)⟩, by rw [regularPart_isolatedTimeFlow_eq_univ]; exact mem_univ _⟩

attribute [local instance] borelOf in
/-- **FB-8 at a time that is not a left-accumulation time** (decision D4): on the isolated-time
flow, the slice map of the chart `isolatedTimeChart a` at the time `0` is a measurable embedding,
although `0` is not a left-accumulation time of `{0}` (so `RegularChart.measurableEmbedding_slice`
does not apply). -/
example (a : ℝ) :
    ¬ IsLeftAccumulationTime ({0} : Set ℝ) 0 ∧
      MeasurableEmbedding ((isolatedTimeChart a).slice ⟨0, mem_singleton 0⟩) :=
  ⟨not_isLeftAccumulationTime_singleton 0,
    (isolatedTimeChart a).measurableEmbedding_slice_of_sigmaCompact (mem_singleton 0)⟩

/-- The `0`-dimensional slice manifold of the isolated-time flow at the time `0` is nonempty: it
contains the regular point `(0, 0)`, through the chart `isolatedTimeChart 0`. -/
private theorem nonempty_sliceManifold_isolatedTimeFlow :
    Nonempty (SliceManifold isolatedTimeFlow 0 0) := by
  obtain ⟨z, -⟩ := SliceManifold.exists_val_eq_of_toSpaceTime_eq isolatedTimePoint
    (isolatedTimeChart 0) (a := (0 : EuclideanSpace ℝ (Fin 0))) (mem_singleton 0) rfl
  exact ⟨z⟩

/-- **The left-accumulation hypothesis of `SliceManifold.isOpenEmbedding_toSlice` cannot be
dropped**: on the isolated-time flow, the inclusion of the `0`-dimensional slice manifold into the
slice `ℝ` at the time `0` is not an open embedding. The slice manifold is discrete, so the image
of a point would be an open point of `ℝ`. -/
example : ¬ IsOpenEmbedding (SliceManifold.toSlice (F := isolatedTimeFlow) (n := 0)
    (mem_singleton (0 : ℝ))) := by
  intro h
  obtain ⟨z⟩ := nonempty_sliceManifold_isolatedTimeFlow
  have hz := h.isOpenMap {z} (isOpen_singleton_of_eq_zero rfl z)
  rw [image_singleton] at hz
  have hz' : IsOpen ({(SliceManifold.toSlice (mem_singleton (0 : ℝ)) z : ℝ)} : Set ℝ) := hz
  exact not_isOpen_singleton (X := ℝ) _ hz'

end IsolatedTime

section Abstract

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

/-- **Consumer (FB-4): a chart over a parabolic neighbourhood puts the slice ball in one slice
manifold.** If `ψ` is a chart over `P(x; A, -T⁻, T⁺)` (the conclusion of
`UnscathedChartRealizationK`), the slice ball `B(x, A)` lies in the slice manifold of the time of
`x` in the dimension of `ψ`. -/
example (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {ψ : F.RegularChart} {y : ψ.Carrier} {x : F.regularPart} {A Tm Tp : ℝ}
    (hψ : ψ.IsChartOver hI hIn hcompat y x A Tm Tp) :
    (F.regularPartSpacetime hI hIn hcompat).sliceBall x A ⊆
      range (SliceManifold.val :
        SliceManifold F ((x : F.SpaceTime).time : ℝ) ψ.dim → F.regularPart) :=
  SliceManifold.sliceBall_subset_range_val hI hIn hcompat A ψ hψ.time_mem hψ.apply_eq

/-- **Consumer (FB-4): the chart slice map of IC-49 is an open embedding**, from the agreement
with `φ.toSliceManifold` and the open embedding of the slice manifold into `𝓢.slice t`. -/
example (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (φ : F.RegularChart) (ht : t ∈ φ.openTimes) :
    IsOpenEmbedding
      ((F.regularPartSpacetime hI hIn hcompat).chartSliceMap (φ := φ.toRegularPartChart) ht) := by
  rw [φ.chartSliceMap_toRegularPartChart hI hIn hcompat ht rfl]
  exact (SliceManifold.isOpenEmbedding_toSpacetimeSlice hI hIn hcompat).comp
    (φ.isOpenEmbedding_toSliceManifold ht rfl)

/-- **Consumer (FB-4): coverage.** Every regular point is the image, under the inclusion into
`𝓢.slice t`, of a point of the slice manifold of its time. -/
example (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.regularPart) :
    ∃ (m : ℕ) (z : SliceManifold F ((x : F.SpaceTime).time : ℝ) m),
      (SliceManifold.toSpacetimeSlice hI hIn hcompat z : F.regularPart) = x :=
  let ⟨m, z, hz⟩ := SliceManifold.exists_val_eq x
  ⟨m, z, hz⟩

/-- **Consumer (FB-6): the distance `d_t` is eventually the Riemannian distance of the slice
metric** near every point of the slice manifold. -/
example (ht : t ∈ I) (z : SliceManifold F t n) :
    ∀ᶠ w in 𝓝 z, edist (SliceManifold.toSlice ht z) (SliceManifold.toSlice ht w) =
      riemannianEDistOf (SliceManifold.metric F t n) z w := by
  obtain ⟨U, hU, h⟩ := SliceManifold.exists_mem_nhds_edist_toSlice_eq ht z
  filter_upwards [hU] with w hw using h z (mem_of_mem_nhds hU) w hw

/-- **Consumer (FB-6): open sets of a positive-dimensional slice manifold are open in `X_t`.** -/
example (ht : t ∈ I) (hn : n ≠ 0) {U : Set (SliceManifold F t n)} (hU : IsOpen U) :
    IsOpen (SliceManifold.toSlice ht '' U) :=
  (SliceManifold.isOpenEmbedding_toSlice_of_ne_zero ht hn).isOpenMap U hU

section Measurable

attribute [local instance] borelOf

/-- **Consumer (FB-8): the mass of a chart image at every chart time.** If `φ_t^* ν = w dg'_t`,
then `ν(φ_t(M')) = ∫ w dg'_t`, whether or not `t` is a left-accumulation time. -/
example (φ : F.RegularChart) (ht : t ∈ φ.times) {ν : Measure (F.Slice ⟨t, φ.times_subset ht⟩)}
    {w : φ.Carrier → ℝ≥0∞}
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity w) :
    ν (range (φ.slice ⟨t, ht⟩)) =
      ∫⁻ a, w a ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
  rw [← image_univ, φ.measure_image_slice_of_sigmaCompact ht hν MeasurableSet.univ,
    setLIntegral_univ]

/-- **Consumer (FB-8): Borel sets of the slice manifold have Borel images in `X_t`.** -/
example (hI : I.OrdConnected) (hIn : I.Nontrivial) (ht : t ∈ I) {B : Set (SliceManifold F t n)}
    (hB : MeasurableSet B) : MeasurableSet (SliceManifold.toSlice ht '' B) :=
  (SliceManifold.measurableEmbedding_toSlice hI hIn ht).measurableSet_image.2 hB

end Measurable

/-- **Consumer (FB-7): journal Theorem 9.12(c) on a subinterval.** A bounded heat flow `u` of
`F.restrict hJ`, cross-restricted to an interval `J' ⊆ J`, feeds the chart-wise form
`RegularChart.isHeatOn_of_heatFlow`: every family `v` with `v_t = u_t ∘ φ_t` on `J`
solves the heat equation on every `[c, d] ⊆ J'` with an earlier chart time of `J'`. -/
example (φ : F.RegularChart) {J J' : Set ℝ} (hJ : J ⊆ I) (hJ' : J' ⊆ I) (hJ'J : J' ⊆ J)
    (hcon : J'.OrdConnected) (u : (F.restrict hJ).HeatFlow)
    (hu : ∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) (v : ℝ → φ.Carrier → ℝ)
    (hv : ∀ (t : ℝ) (ht : t ∈ J) (ht' : t ∈ φ.times) (y : φ.Carrier),
      v t y = u.value ⟨t, ht⟩ (φ.slice ⟨t, ht'⟩ y))
    {s c d : ℝ} (hs : s ∈ J') (hs' : s ∈ φ.times) (hsc : s < c) (hd : d ∈ J')
    (hd' : d ∈ φ.times) (hcd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily φ.metric) v :=
  φ.isHeatOn_of_heatFlow hJ' hcon (u.crossRestrict hJ' hJ'J)
    (HeatFlow.exists_abs_value_le_crossRestrict hu hJ' hJ'J) v
    (fun t ht ht' y => hv t (hJ'J ht) ht' y) hs hs' hsc hd hd' hcd

/-- **Consumer (FB-7): journal Theorem 9.12(d) on a subinterval.** A conjugate heat flow of
`F.restrict hJ`, cross-restricted to an interval `J' ⊆ J`, feeds the chart-wise form
`RegularChart.exists_conjugateDensity`: it has a nonnegative chart density on `J'`. -/
example (φ : F.RegularChart) {J J' : Set ℝ} (hJ : J ⊆ I) (hJ' : J' ⊆ I) (hJ'J : J' ⊆ J)
    (hcon : J'.OrdConnected) (μ : (F.restrict hJ).ConjugateHeatFlow) :
    ∃ v : ℝ → φ.Carrier → ℝ, ∀ t, t ∈ J' → t ∈ φ.times →
      (∃ r, r ∈ J' ∧ r ∈ φ.times ∧ t < r) → ∀ y, 0 ≤ v t y := by
  obtain ⟨v, hv, -⟩ := φ.exists_conjugateDensity hJ' hcon (μ.crossRestrict hJ' hJ'J)
  exact ⟨v, hv⟩

/-- **FB-7, the conjugate heat kernel**: the conjugate heat kernel based at `(T, x)`, a conjugate
heat flow over `I ∩ (-∞, T]`, cross-restricts to `I ∩ [s, T]` with the same kernel measures. -/
example (T : I) (x : F.Slice T) (s : ℝ) (r : (I ∩ Icc s T : Set ℝ)) :
    ((conjugateHeatKernel F T x).crossRestrict inter_subset_left
        (fun _ hr => ⟨hr.1, hr.2.2⟩ : I ∩ Icc s T ⊆ I ∩ Iic (T : ℝ))).probability r =
      F.kernelProbability ⟨r, r.2.1⟩ T r.2.2.2 x :=
  rfl

end Abstract

end Bamler.MetricFlow.SliceManifoldBridgeExamples

end
