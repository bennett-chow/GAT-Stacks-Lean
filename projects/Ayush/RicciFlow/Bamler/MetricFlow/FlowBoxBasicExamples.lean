/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealizationExamples
import RicciFlow.Bamler.MetricFlow.ChartRealizationWindow
import RicciFlow.Bamler.MetricFlow.SliceBallDimension
import RicciFlow.Bamler.MetricFlow.RegularChartMeasureExamples
import RicciFlow.Bamler.Spacetime.SliceTopology

/-!
# Checks of the flow-box basics (lanes FB-0 and FB-1)

Companion of `RicciFlow.Bamler.Spacetime.FlowBoxBasic`, `RicciFlow.Bamler.Spacetime.SliceTopology`,
`RicciFlow.Bamler.MetricFlow.ChartRealizationWindow` and
`RicciFlow.Bamler.MetricFlow.SliceBallDimension`.

- On IC-46's witness, the shrinking round sphere (`sphereFlow`, every parabolic neighbourhood
  unscathed, the identity chart over each of them): the per-flow reduction
  `RegularChart.exists_isChartOver_of_forall_nonneg` with its `T^± ≥ 0` hypothesis discharged;
  `IsUnscathed.max_zero` for a window that misses `t(x)`; `IsUnscathed.zero_zero`;
  `IsChartOver.mono_window` and `IsChartOver.of_window_eq_empty`; the dimension constancy
  `RegularChart.dim_eq_of_mem_sliceBall` (every regular chart through a point of `B(x, A)` has
  the dimension of the identity chart); uniform short-time survival.
- On an abstract Ricci flow spacetime: a consumer of `isOpen_sliceBall`,
  `exists_pos_forall_survival_near` and `isWorldlineOn_survivalPoint`, which gives each point of
  an unscathed ball a worldline on the window together with `(t - ε, t + ε)`, and a consumer of
  `IsUnscathed.isCompact_closure_of_lt`.
- `MaxZeroCounterexample.not_max_zero`: `IsUnscathed.max_zero` fails without its hypothesis
  `hne`. The spacetime is `(4, 10)` over `I = (0, 10)` (one `0`-dimensional chart); at
  `t(x) = 5` with `T⁻ = 10`, `T⁺ = -5` the closed window `[-5, 0]` misses `I`, so
  `P(x; 1, -10, -5)` is unscathed, while `P(x; 1, -10, 0)` is not (`x` does not survive until
  time `3`).
-/

open Set Filter Topology
open DifferentialGeometry
open RicciFlow.Geometry Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.SmoothFlow.ShrinkingRoundSphere

/-- The Ricci flow spacetime `R` of the regular part of `sphereFlow`, in this file. -/
local notation "𝓡ₛ" =>
  sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow

/-- **The per-flow reduction on the shrinking round sphere**: its hypothesis (charts over the
unscathed neighbourhoods with `T^± ≥ 0`) holds, so every unscathed `P(x; A, -T⁻, T⁺)`, `A > 0`,
with arbitrary real `T^±`, carries a regular chart over it. -/
theorem exists_isChartOver_of_forall_nonneg_sphereFlow (x : sphereFlow.regularPart)
    (A Tm Tp : ℝ) (hA : 0 < A) :
    ∃ (ψ : sphereFlow.RegularChart) (y : ψ.Carrier),
      ψ.IsChartOver ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow y x A Tm Tp :=
  RegularChart.exists_isChartOver_of_forall_nonneg ordConnected_Iio nontrivial_Iio_zero
    compatible_sphereFlow (fun x A Tm Tp _ _ _ _ => exists_isChartOver_sphereFlow x A Tm Tp) x hA
    (isUnscathed_sphereFlow x A Tm Tp)

/-- **`IsUnscathed.max_zero` on the shrinking round sphere**, for the window
`[t - 1, t - 1/2]`, which misses `t = t(x)` but meets `I = (-∞, 0)`: it yields unscathedness of
`P(x; A, -1, 0)`. -/
theorem isUnscathed_max_zero_sphereFlow (x : sphereFlow.regularPart) (A : ℝ) :
    (𝓡ₛ).IsUnscathed x A 1 0 := by
  have ht : (𝓡ₛ).time x < 0 := (𝓡ₛ).time_mem x
  have hne : (Icc ((𝓡ₛ).time x - 1) ((𝓡ₛ).time x + -(1 / 2)) ∩ Iio 0).Nonempty :=
    ⟨(𝓡ₛ).time x - 1, ⟨le_rfl, by linarith⟩, by simp only [mem_Iio]; linarith⟩
  have h := (isUnscathed_sphereFlow x A 1 (-(1 / 2))).max_zero hne
  rwa [max_eq_left zero_le_one, max_eq_right (by norm_num : -(1 / 2 : ℝ) ≤ 0)] at h

/-- `IsUnscathed.zero_zero` on the shrinking round sphere. -/
example (x : sphereFlow.regularPart) (A Tm Tp : ℝ) : (𝓡ₛ).IsUnscathed x A 0 0 :=
  (isUnscathed_sphereFlow x A Tm Tp).zero_zero

/-- `IsChartOver.mono_window` on the identity chart of the shrinking round sphere. -/
example (x : sphereFlow.regularPart) (A Tm Tp : ℝ) :
    sphereChart.IsChartOver ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow
      (x : sphereFlow.SpaceTime).point x A (min Tm 0) (min Tp 0) :=
  (isChartOver_sphereChart x A Tm Tp).mono_window (min_le_left _ _) (min_le_left _ _)

/-- `IsChartOver.of_window_eq_empty` on the identity chart of the shrinking round sphere: the
open window `(t + 1, t - 1)` is empty. -/
example (x : sphereFlow.regularPart) (A : ℝ) :
    sphereChart.IsChartOver ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow
      (x : sphereFlow.SpaceTime).point x A (-1) (-1) :=
  (isChartOver_sphereChart x A 0 0).of_window_eq_empty <|
    eq_empty_iff_forall_notMem.2 fun _ hr => by linarith [hr.1.1, hr.1.2]

/-- **Dimension constancy on the shrinking round sphere**: every regular chart through a point of
the slice ball `B(x, A)` of `R` has the dimension of the identity chart. -/
theorem dim_eq_of_mem_sliceBall_sphereFlow {x z : sphereFlow.regularPart} {A : ℝ}
    (hz : z ∈ (𝓡ₛ).sliceBall x A) (ψ : sphereFlow.RegularChart) {b : ψ.Carrier} {s : ℝ}
    (hs : s ∈ ψ.times) (hb : ψ.toSpaceTime (b, ⟨s, hs⟩) = z) : ψ.dim = sphereChart.dim :=
  (RegularChart.dim_eq_of_mem_sliceBall ordConnected_Iio nontrivial_Iio_zero
    compatible_sphereFlow hz sphereChart ψ (isChartOver_sphereChart x A 0 0).time_mem hs
    (isChartOver_sphereChart x A 0 0).apply_eq hb).symm

/-- The hypotheses of `dim_eq_of_mem_sliceBall_sphereFlow` are satisfiable: `x ∈ B(x, A)` for
`A > 0`, read in the identity chart. -/
example (x : sphereFlow.regularPart) {A : ℝ} (hA : 0 < A) : sphereChart.dim = sphereChart.dim :=
  dim_eq_of_mem_sliceBall_sphereFlow ((𝓡ₛ).mem_sliceBall_self hA) sphereChart
    (isChartOver_sphereChart x A 0 0).time_mem (isChartOver_sphereChart x A 0 0).apply_eq

/-- Uniform short-time survival on the shrinking round sphere, from unscathedness, and the
openness of the slice ball. -/
example (x : sphereFlow.regularPart) (A : ℝ) :
    IsOpen (((↑) : (𝓡ₛ).slice ((𝓡ₛ).time x) → sphereFlow.regularPart) ⁻¹' (𝓡ₛ).sliceBall x A) ∧
      ∃ ε > 0, ∀ y ∈ (𝓡ₛ).sliceBall x A,
        Ioo ((𝓡ₛ).time x - ε) ((𝓡ₛ).time x + ε) ∩ Iio 0 ⊆ (𝓡ₛ).survivalTimes y :=
  ⟨(𝓡ₛ).isOpen_sliceBall x A, (isUnscathed_sphereFlow x A 0 0).exists_pos_forall_survival_near⟩

end Bamler.SmoothFlow.ShrinkingRoundSphere

namespace RicciFlow.Geometry.RicciFlowSpacetime

variable {I : Set ℝ} {𝓜 : Type*} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)

/-- **Consumer (flow-box time interval)**: if `P(x; A, -T⁻, T⁺)` is unscathed, the ball
`B_{g_t}(x, A)` is open in `𝓜_t`, and for some `ε > 0` each of its points moves along an integral
curve of `∂_𝔱` on `([t - T⁻, t + T⁺] ∪ (t - ε, t + ε)) ∩ I` (the convex hull of this set is the
time interval of the flow box; `ordConnected_survivalTimes`). -/
example {x : 𝓜} {A Tm Tp : ℝ} (h : 𝓢.IsUnscathed x A Tm Tp) :
    IsOpen (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x A) ∧
      ∃ ε > 0, ∀ y ∈ 𝓢.sliceBall x A, 𝓢.IsWorldlineOn (𝓢.survivalPoint y)
        ((Icc (𝓢.time x - Tm) (𝓢.time x + Tp) ∪ Ioo (𝓢.time x - ε) (𝓢.time x + ε)) ∩ I) := by
  obtain ⟨ε, hε, hsurv⟩ := exists_pos_forall_survival_near h.1
  refine ⟨𝓢.isOpen_sliceBall x A, ε, hε, fun y hy => isWorldlineOn_survivalPoint ?_⟩
  rw [union_inter_distrib_right]
  exact union_subset (h.2 y hy) (hsurv y hy)

/-- **Consumer (margin lemma A1, first step)**: if `P(x; A, -T⁻, 0)` is unscathed and `a < A`,
the closure of `B_{g_t}(x, a)` in `𝓜_t` is compact, lies in `B_{g_t}(x, A)`, and has a uniform
short-time survival `ε > 0`. -/
example {x : 𝓜} {A T a : ℝ} (h : 𝓢.IsUnscathed x A T 0) (ha : a < A) :
    closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x a) ⊆
        ((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x A ∧
      ∃ ε > 0, ∀ y ∈ closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x a),
        Ioo (𝓢.time x - ε) (𝓢.time x + ε) ∩ I ⊆ 𝓢.survivalTimes y :=
  ⟨(h.isCompact_closure_of_lt ha).2,
    exists_pos_forall_survival_near_of_isCompact (h.isCompact_closure_of_lt ha).1⟩

/-- Chart slices of atlas charts are open embeddings into the slice, and each point of a chart
slice lies in the slice ball of radius `r` about another one when their chart distance is
`< r`. -/
example {φ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas) {t : ℝ} (ht : t ∈ φ.times)
    (a b : φ.Carrier) {r : ℝ} (hab : riemannianEDistOf (φ.metric t) a b < ENNReal.ofReal r) :
    IsOpenEmbedding (𝓢.chartSliceMap ht) ∧
      (𝓢.chartSliceMap ht b : 𝓜) ∈ 𝓢.sliceBall (𝓢.chartSliceMap ht a) r :=
  ⟨𝓢.isOpenEmbedding_chartSliceMap ht, by simp only [time_chart_apply, coe_chartSliceMap],
    by simpa only [coe_chartSliceMap, time_chart_apply] using
      (𝓢.sliceEDist_le hφ a b ⟨t, ht⟩ rfl).trans_lt hab⟩

end RicciFlow.Geometry.RicciFlowSpacetime

namespace RicciFlow.Geometry.RicciFlowSpacetime.MaxZeroCounterexample

/-- The single product chart `ℝ⁰ × (4, 10) → (4, 10)`, `(⋆, s) ↦ s`, of the counterexample: the
static `0`-dimensional Ricci flow over the chart interval `(4, 10)`, which is open in
`I = (0, 10)`. -/
def lateChart : SpacetimeChart (Ioo (0 : ℝ) 10) (Ioo (4 : ℝ) 10) fun p => (p : ℝ) where
  dim := onePointChart.dim
  Carrier := onePointChart.Carrier
  times := Ioo 4 10
  ordConnected_times := ordConnected_Ioo
  times_subset := Ioo_subset_Ioo_left (by norm_num)
  times_mem_nhdsWithin _ ht := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)
  metric := onePointChart.metric
  isRicciFlowOn := onePointChart.isRicciFlowOn.mono (subset_univ _)
  toFun p := p.2
  isOpenEmbedding := by
    have : Subsingleton onePointChart.Carrier :=
      RicciFlow.Geometry.subsingleton_euclideanSpace_of_eq_zero rfl
    have : Unique onePointChart.Carrier := uniqueOfSubsingleton (0 : EuclideanSpace ℝ (Fin 0))
    exact (Homeomorph.uniqueProd onePointChart.Carrier (Ioo (4 : ℝ) 10)).isOpenEmbedding
  time_toFun _ := rfl

/-- The Ricci flow spacetime `(4, 10)` over `I = (0, 10)`, with the single chart `lateChart`: its
points do not survive to times `≤ 4`. -/
def lateSpacetime : RicciFlowSpacetime (Ioo (0 : ℝ) 10) (Ioo (4 : ℝ) 10) :=
  ofChart lateChart (eq_univ_of_forall fun z => ⟨((0 : EuclideanSpace ℝ (Fin 0)), z), rfl⟩)
    ordConnected_Ioo
    fun _ => ⟨1, ⟨by norm_num, by norm_num⟩, 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The point `5` of the spacetime `(4, 10)`. -/
def five : Ioo (4 : ℝ) 10 :=
  ⟨5, by norm_num, by norm_num⟩

/-- **`IsUnscathed.max_zero` needs its hypothesis `hne`.** In the spacetime `(4, 10)` over
`I = (0, 10)`, at `x = 5`: `P(x; 1, -10, -5)` is unscathed (its closed window `[-5, 0]` misses
`I`, and the slice through `x` is a point), its window misses `I`, and yet
`P(x; 1, -max(10, 0), max(-5, 0)) = P(x; 1, -10, 0)` is not unscathed (`x` does not survive
until time `3`). -/
theorem not_max_zero :
    lateSpacetime.IsUnscathed five 1 10 (-5) ∧
      Icc (lateSpacetime.time five - 10) (lateSpacetime.time five + -5) ∩ Ioo 0 10 = ∅ ∧
      ¬ lateSpacetime.IsUnscathed five 1 (max 10 0) (max (-5) 0) := by
  have h5 : lateSpacetime.time five = 5 := rfl
  have hempty : Icc (lateSpacetime.time five - 10) (lateSpacetime.time five + -5) ∩
      Ioo 0 10 = ∅ :=
    eq_empty_iff_forall_notMem.2 fun r hr => by linarith [hr.1.2, hr.2.1]
  refine ⟨⟨?_, fun y _ => by rw [hempty]; exact empty_subset _⟩, hempty, fun h => ?_⟩
  · have : Subsingleton (lateSpacetime.slice (lateSpacetime.time five)) :=
      ⟨fun a b => Subtype.ext (Subtype.ext (a.2.trans b.2.symm))⟩
    exact subsingleton_of_subsingleton.isCompact
  · obtain ⟨z, hz⟩ := h.2 five (lateSpacetime.mem_sliceBall_self one_pos)
      ⟨⟨by rw [h5, max_eq_left (by norm_num : (0 : ℝ) ≤ 10)]; norm_num,
        by rw [h5, max_eq_right (by norm_num : (-5 : ℝ) ≤ 0)]; norm_num⟩,
        (by norm_num : (3 : ℝ) ∈ Ioo 0 10)⟩
    have h3 : ((z : ℝ)) = 3 := hz.time_eq
    linarith [z.2.1]

end RicciFlow.Geometry.RicciFlowSpacetime.MaxZeroCounterexample

end
