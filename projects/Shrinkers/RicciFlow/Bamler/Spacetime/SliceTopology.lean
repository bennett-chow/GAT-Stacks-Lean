/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.FlowBoxBasic
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-!
# Topology of the time slices of a Ricci flow spacetime

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.1,
Definitions 9.2 and 9.6. Lane FB-1 of the flow-box plan (scout S-FLOWBOX) toward the named
hypothesis `UnscathedChartRealizationK`. Everything is stated for an abstract Ricci flow spacetime
`𝓢 : RicciFlowSpacetime I 𝓜`, with the slice `𝓜_t` carrying the subspace topology of `𝓜`.

## Main definitions

- `chartSliceMap ht`: the slice map `y ↦ φ(y, t)` of a product chart `φ` at a chart time `t`,
  with values in the slice `𝓜_t`.

## Main results

- `isOpenEmbedding_chartSliceMap`: the slice map of a product chart at a chart time is an open
  embedding into `𝓜_t` (for every product chart, not only those of the atlas).
- `continuous_toSliceSpace`, `continuous_sliceEDist`: the subspace topology of `𝓜_t` is finer
  than the topology of `d_{g_t}` (chart balls are open and chart slice maps are open
  embeddings), so `z ↦ d_{g_t}(x, z)` is continuous on `𝓜_t`. That the two topologies agree is
  not formalized and not used.
- `isOpen_sliceBall`, `isClosed_sliceEDist_le`: distance balls `B_{g_t}(x, A)` are open in
  `𝓜_t` and closed sublevel sets of `d_{g_t}(x, ·)` are closed.
- `closure_sliceBall_subset`: for `a < A` the closure of `B_{g_t}(x, a)` in `𝓜_t` lies in
  `B_{g_t}(x, A)`; with unscathedness, `IsUnscathed.isCompact_closure_of_lt`.
- `exists_pos_forall_survival_near_of_isCompact`, `exists_pos_forall_survival_near`: a compact
  subset of `𝓜_t` (for instance the compact closure of an unscathed ball) has a uniform time
  `ε > 0` such that each of its points survives until every time of `(t - ε, t + ε) ∩ I`.
-/

open Set Filter Topology
open DifferentialGeometry
open scoped ENNReal

noncomputable section

namespace RicciFlow.Geometry.RicciFlowSpacetime

universe u

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)

section ChartSlice

/-- **The slice map of a product chart** at a chart time `t`: `y ↦ φ(y, t)`, with values in the
slice `𝓜_t`. -/
def chartSliceMap {φ : SpacetimeChart I 𝓜 𝓢.time} {t : ℝ} (ht : t ∈ φ.times) :
    φ.Carrier → 𝓢.slice t :=
  fun y => ⟨φ (y, ⟨t, ht⟩), 𝓢.time_chart_apply _ _⟩

@[simp] theorem coe_chartSliceMap {φ : SpacetimeChart I 𝓜 𝓢.time} {t : ℝ} (ht : t ∈ φ.times)
    (y : φ.Carrier) : (𝓢.chartSliceMap ht y : 𝓜) = φ (y, ⟨t, ht⟩) :=
  rfl

/-- The image of the slice map of `φ` at time `t` is the part of `𝓜_t` in the image of `φ`. -/
theorem range_chartSliceMap {φ : SpacetimeChart I 𝓜 𝓢.time} {t : ℝ} (ht : t ∈ φ.times) :
    range (𝓢.chartSliceMap ht) = ((↑) : 𝓢.slice t → 𝓜) ⁻¹' range φ := by
  ext ⟨z, hz⟩
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(y, ⟨t, ht⟩), congrArg Subtype.val hy⟩
  · rintro ⟨⟨y, ⟨s, hs⟩⟩, hy⟩
    obtain rfl : s = t := (φ.time_eq_of_apply_eq hy).symm.trans (𝓢.mem_slice.1 hz)
    exact ⟨y, Subtype.ext hy⟩

/-- **Chart slices are open embeddings into the slice** (lane FB-1): for a product chart `φ` and a
chart time `t`, the slice map `y ↦ φ(y, t)` is a homeomorphism of the chart manifold onto an open
subset of `𝓜_t`. -/
theorem isOpenEmbedding_chartSliceMap {φ : SpacetimeChart I 𝓜 𝓢.time} {t : ℝ}
    (ht : t ∈ φ.times) : IsOpenEmbedding (𝓢.chartSliceMap ht) := by
  refine ⟨?_, ?_⟩
  · have h : IsEmbedding fun y : φ.Carrier => φ (y, ⟨t, ht⟩) :=
      φ.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft _)
    exact h.codRestrict (𝓢.slice t) fun y => 𝓢.time_chart_apply φ (y, ⟨t, ht⟩)
  · rw [range_chartSliceMap]
    exact φ.isOpen_range.preimage continuous_subtype_val

end ChartSlice

section Distance

/-- **Points near `z` in the slice are `d_{g_t}`-close to `z`**: for every `ε > 0`, every point of
`𝓜_t` close enough to `z` in the subspace topology has `d_{g_t}(z, ·) < ε` (read in an atlas chart
through `z`, whose chart balls are open). -/
theorem eventually_sliceEDist_lt {t : ℝ} (z : 𝓢.slice t) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ w : 𝓢.slice t in 𝓝 z, 𝓢.sliceEDist t z w < ε := by
  obtain ⟨φ, hφ, ⟨b, ⟨s, hs⟩⟩, hb⟩ := 𝓢.exists_mem_range z
  obtain rfl : s = t := (φ.time_eq_of_apply_eq hb).symm.trans (𝓢.mem_slice.1 z.2)
  obtain rfl : 𝓢.chartSliceMap hs b = z := Subtype.ext hb
  have hcont : Continuous fun c => riemannianEDistOf (φ.metric s) b c := by
    unfold riemannianEDistOf
    exact Geometry.Riemannian.continuous_riemannianEDist _ b
  have hopen : IsOpen {c | riemannianEDistOf (φ.metric s) b c < ε} :=
    isOpen_lt hcont continuous_const
  have hb' : b ∈ {c | riemannianEDistOf (φ.metric s) b c < ε} := by
    change riemannianEDistOf (φ.metric s) b b < ε
    rw [riemannianEDistOf_self]
    exact hε
  filter_upwards [((𝓢.isOpenEmbedding_chartSliceMap hs).isOpenMap _ hopen).mem_nhds
    (mem_image_of_mem _ hb')] with w ⟨c, hc, hcw⟩
  rw [← hcw]
  exact (𝓢.sliceEDist_le hφ b c ⟨s, hs⟩ rfl).trans_lt hc

/-- **The subspace topology of the slice is finer than the topology of `d_{g_t}`**: the identity
`𝓜_t → SliceSpace t` is continuous. -/
theorem continuous_toSliceSpace (t : ℝ) :
    Continuous (𝓢.toSliceSpace : 𝓢.slice t → 𝓢.SliceSpace t) := by
  refine continuous_iff_continuousAt.2 fun z => EMetric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [𝓢.eventually_sliceEDist_lt z hε] with w hw
  rw [edist_sliceSpace, sliceEDist_comm]
  exact hw

/-- **The distance from a point is continuous on the slice**: `z ↦ d_{g_t}(x, z)` is continuous
on `𝓜_t` with its subspace topology, for every `x ∈ 𝓜` (constant `∞` if `x ∉ 𝓜_t`). -/
theorem continuous_sliceEDist (x : 𝓜) (t : ℝ) :
    Continuous fun z : 𝓢.slice t => 𝓢.sliceEDist t x z := by
  by_cases hx : 𝓢.time x = t
  · exact (continuous_const (y := 𝓢.toSliceSpace (⟨x, hx⟩ : 𝓢.slice t))).edist
      (𝓢.continuous_toSliceSpace t)
  · simp only [𝓢.sliceEDist_eq_top_of_time_ne hx]
    exact continuous_const

/-- **Distance balls are open in the slice** (lane FB-1): `B_{g_t}(x, A)`, `t = t(x)`, is open in
`𝓜_t` with its subspace topology. -/
theorem isOpen_sliceBall (x : 𝓜) (A : ℝ) :
    IsOpen (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x A) := by
  have h : ((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x A =
      {z : 𝓢.slice (𝓢.time x) | 𝓢.sliceEDist (𝓢.time x) x z < ENNReal.ofReal A} := by
    ext z
    exact ⟨fun hz => hz.2, fun hz => ⟨z.2, hz⟩⟩
  rw [h]
  exact isOpen_lt (𝓢.continuous_sliceEDist x _) continuous_const

/-- **Closed sublevel sets of the distance are closed in the slice** (lane FB-1):
`{z ∈ 𝓜_t : d_{g_t}(x, z) ≤ a}` is closed in `𝓜_t`, for every `x ∈ 𝓜`, `t` and `a ∈ [0, ∞]`. -/
theorem isClosed_sliceEDist_le (x : 𝓜) (t : ℝ) (a : ℝ≥0∞) :
    IsClosed {z : 𝓢.slice t | 𝓢.sliceEDist t x z ≤ a} :=
  isClosed_le (𝓢.continuous_sliceEDist x t) continuous_const

/-- The closure of `B_{g_t}(x, a)` in `𝓜_t` lies in the closed sublevel set
`{d_{g_t}(x, ·) ≤ a}`. -/
theorem closure_sliceBall_subset_sliceEDist_le (x : 𝓜) (a : ℝ) :
    closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x a) ⊆
      {z : 𝓢.slice (𝓢.time x) | 𝓢.sliceEDist (𝓢.time x) x z ≤ ENNReal.ofReal a} :=
  closure_minimal (fun _ hz => hz.2.le) (𝓢.isClosed_sliceEDist_le x _ _)

variable {𝓢} in
/-- **The closure of a smaller ball lies in the larger ball** (lane FB-1): for `a < A`, the closure
of `B_{g_t}(x, a)` in `𝓜_t` lies in `B_{g_t}(x, A)`. (For `A ≤ 0` the smaller ball is empty.) -/
theorem closure_sliceBall_subset {x : 𝓜} {a A : ℝ} (h : a < A) :
    closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x a) ⊆
      ((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x A := by
  rcases le_or_gt A 0 with hA | hA
  · have h0 : ((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x a = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
      have hz' := hz.2
      rw [ENNReal.ofReal_of_nonpos (by linarith)] at hz'
      exact ENNReal.not_lt_zero hz'
    rw [h0, closure_empty]
    exact empty_subset _
  · intro z hz
    exact ⟨z.2, (𝓢.closure_sliceBall_subset_sliceEDist_le x a hz).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hA).2 h)⟩

variable {𝓢} in
/-- **Smaller unscathed balls are compactly contained** (lane FB-1): if `P(x; A, -T⁻, T⁺)` is
unscathed and `a < A`, the closure of `B_{g_t}(x, a)` in `𝓜_t` is compact and lies in
`B_{g_t}(x, A)`. -/
theorem IsUnscathed.isCompact_closure_of_lt {x : 𝓜} {A Tm Tp a : ℝ}
    (h : 𝓢.IsUnscathed x A Tm Tp) (ha : a < A) :
    IsCompact (closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x a)) ∧
      closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x a) ⊆
        ((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x A :=
  ⟨(h.mono ha.le le_rfl le_rfl).1, closure_sliceBall_subset ha⟩

end Distance

section SurvivalNear

variable {𝓢}

/-- **Uniform short-time survival on a compact subset of a slice** (lane FB-1): for a compact
`K ⊆ 𝓜_t` there is `ε > 0` such that every point of `K` survives until every time of
`(t - ε, t + ε) ∩ I`. Each point of `𝓜_t` lies in the open chart slice of an atlas chart whose
interval contains `(t - ε, t + ε) ∩ I` for some `ε > 0` (chart intervals are open in `I`), and
the points of that chart slice survive along their chart lines; finitely many charts cover `K`. -/
theorem exists_pos_forall_survival_near_of_isCompact {t : ℝ} {K : Set (𝓢.slice t)}
    (hK : IsCompact K) :
    ∃ ε > 0, ∀ y ∈ K, Ioo (t - ε) (t + ε) ∩ I ⊆ 𝓢.survivalTimes y := by
  refine hK.induction_on
    (p := fun S => ∃ ε > 0, ∀ y ∈ S, Ioo (t - ε) (t + ε) ∩ I ⊆ 𝓢.survivalTimes y)
    ⟨1, one_pos, fun _ hy => hy.elim⟩ (fun S T hST ⟨ε, hε, h⟩ => ⟨ε, hε, fun y hy => h y (hST hy)⟩)
    (fun S T ⟨ε, hε, h⟩ ⟨δ, hδ, h'⟩ => ?_) fun z _ => ?_
  · refine ⟨min ε δ, lt_min hε hδ, fun y hy => ?_⟩
    rcases hy with hy | hy
    · exact (inter_subset_inter_left _ (Ioo_subset_Ioo (by linarith [min_le_left ε δ])
        (by linarith [min_le_left ε δ]))).trans (h y hy)
    · exact (inter_subset_inter_left _ (Ioo_subset_Ioo (by linarith [min_le_right ε δ])
        (by linarith [min_le_right ε δ]))).trans (h' y hy)
  · obtain ⟨φ, hφ, ⟨b, ⟨s, hs⟩⟩, hb⟩ := 𝓢.exists_mem_range z
    obtain rfl : s = t := (φ.time_eq_of_apply_eq hb).symm.trans (𝓢.mem_slice.1 z.2)
    obtain ⟨ε, hε, hεφ⟩ := Metric.mem_nhdsWithin_iff.1 (φ.times_mem_nhdsWithin s hs)
    refine ⟨range (𝓢.chartSliceMap hs), mem_nhdsWithin_of_mem_nhds
      ((𝓢.isOpenEmbedding_chartSliceMap hs).isOpen_range.mem_nhds ⟨b, Subtype.ext hb⟩), ε, hε,
      ?_⟩
    rintro _ ⟨c, rfl⟩ r hr
    have hrφ : r ∈ φ.times := hεφ ⟨by rw [Real.ball_eq_Ioo]; exact hr.1, hr.2⟩
    exact (survivesTo_chart_of_mem_times hφ c hs hrφ).mem_survivalTimes

/-- **Uniform short-time survival on a relatively compact ball** (lane FB-1): if the closure of
`B_{g_t}(x, A)` in `𝓜_t`, `t = t(x)`, is compact, there is `ε > 0` such that every point of
`B_{g_t}(x, A)` survives until every time of `(t - ε, t + ε) ∩ I`. -/
theorem exists_pos_forall_survival_near {x : 𝓜} {A : ℝ}
    (hc : IsCompact (closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x A))) :
    ∃ ε > 0, ∀ y ∈ 𝓢.sliceBall x A,
      Ioo (𝓢.time x - ε) (𝓢.time x + ε) ∩ I ⊆ 𝓢.survivalTimes y := by
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_survival_near_of_isCompact hc
  exact ⟨ε, hε, fun y hy => h ⟨y, hy.1⟩ (subset_closure hy)⟩

/-- **Uniform short-time survival on an unscathed ball**: if `P(x; A, -T⁻, T⁺)` is unscathed,
there is `ε > 0` such that every point of `B_{g_t}(x, A)` survives until every time of
`(t - ε, t + ε) ∩ I`, `t = t(x)`. -/
theorem IsUnscathed.exists_pos_forall_survival_near {x : 𝓜} {A Tm Tp : ℝ}
    (h : 𝓢.IsUnscathed x A Tm Tp) :
    ∃ ε > 0, ∀ y ∈ 𝓢.sliceBall x A,
      Ioo (𝓢.time x - ε) (𝓢.time x + ε) ∩ I ⊆ 𝓢.survivalTimes y :=
  RicciFlowSpacetime.exists_pos_forall_survival_near h.1

end SurvivalNear

end RicciFlow.Geometry.RicciFlowSpacetime

end
