/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SliceMetric
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import DifferentialGeometry.Geometry.Metric.Distance.Neighborhood

/-!
# Slice distances on the slice manifold

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definition 9.11
(3) and Theorem 9.12(a). A prerequisite of lane FB-6 of the flow-box plan (scout S-FLOWBOX) toward
the named hypothesis `UnscathedChartRealizationK`: on the slice manifold `SliceManifold F t n`
(IC-50) with its metric `SliceManifold.metric F t n` (IC-51), the distance `d_t` of the metric
flow is locally the Riemannian distance of the slice metric.

## Main definitions

- `SliceManifold.toSlice ht`: the point of the metric-flow slice `X_t = F.Slice ⟨t, ht⟩`
  underlying a point of the slice manifold (R-FB3 advisory A3). On chart points it is
  definitionally the slice map: `toSlice ht (ι_φ a) = φ_t a`.

## Main results

- `RegularChart.exists_mem_nhds_riemannianEDistOf_sliceMetric_eq`: near every chart point, the
  slice map `ι_φ` preserves distances from `d_{g'_{φ,t}}` to the Riemannian distance of the slice
  metric (the two-point form of IC-51's `exists_riemannianEDistOf_sliceMetric_eq`).
- `SliceManifold.exists_mem_nhds_edist_toSlice_eq`: every point of the slice manifold has a
  neighbourhood on which `d_t(z, w) = d_{g_t}(z, w)`, `g_t = SliceManifold.metric F t n`
  (Definition 9.11 (3) composed with the previous result).
- Topology comparison: `SliceManifold.continuous_toSlice`, `SliceManifold.injective_toSlice` (no
  hypotheses); `SliceManifold.isOpenEmbedding_toSlice`: if `t` is a left-accumulation time of `I`,
  `toSlice` is an open embedding, so the subspace topology of the slice manifold is the topology of
  `d_t` and the slice manifold is open in `(X_t, d_t)`. The hypothesis holds when `n ≠ 0`
  (`SliceManifold.isOpenEmbedding_toSlice_of_ne_zero`) and when `I` is an interval with at least
  two points (`SliceManifold.isOpenEmbedding_toSlice_of_ordConnected`, through
  `RegularChart.isLeftAccumulationTime_of_mem_openTimes`). It cannot be dropped: see the
  isolated-time flow in `SliceManifoldBridgeExamples`.
- `SliceManifold.measurableEmbedding_toSlice`: `toSlice` is a measurable embedding (for FB-8).

## Not formalized

The topology of IC-49's chain distance `𝓢.sliceEDist` (Definition 9.2) on `𝓢.slice t` is only
known to be coarser than the subspace topology (IC-49's `continuous_toSliceSpace`). The converse
would follow from the chain bound `d_{g_t}(z, w) ≤ 𝓢.sliceEDist t z w` on the slice manifold, which
needs the inequality `d_{g_t}(ι_φ b, ι_φ c) ≤ d_{g'_{φ,t}}(b, c)` for all `b, c` (curves pushed
forward by the local isometry `ι_φ`) and an induction along chains of `chartSliceEDist`; it is not
done here.
-/

open Set Filter Topology Manifold
open DifferentialGeometry RicciFlow.Geometry
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

namespace RegularChart

/-- **Slice maps preserve distances near every chart point** (the two-point form of IC-51's
`exists_riemannianEDistOf_sliceMetric_eq`): near `a`, the slice map `ι_φ` carries the distance of
`g'_{φ,t}` to the Riemannian distance of the slice metric. -/
theorem exists_mem_nhds_riemannianEDistOf_sliceMetric_eq (φ : F.RegularChart)
    (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (a : φ.Carrier) :
    ∃ U ∈ 𝓝 a, ∀ b ∈ U, ∀ c ∈ U,
      riemannianEDistOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn b)
          (φ.toSliceManifold ht hn c) =
        riemannianEDistOf (φ.metric t) b c := by
  obtain ⟨R, hR, hball⟩ := exists_riemannianBallOf_subset_of_mem_nhds
    (SliceManifold.metric F t n) (φ.toSliceManifold ht hn a)
    ((φ.isOpen_range_toSliceManifold ht hn).mem_nhds (mem_range_self a))
  have hcont : Continuous fun c => riemannianEDistOf (SliceManifold.metric F t n)
      (φ.toSliceManifold ht hn a) (φ.toSliceManifold ht hn c) :=
    (Geometry.Riemannian.continuous_riemannianEDist (SliceManifold.metric F t n)
      (φ.toSliceManifold ht hn a)).comp (φ.continuous_toSliceManifold ht hn)
  have hR3 : (0 : ℝ) < R / 3 := by positivity
  refine ⟨{c | riemannianEDistOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn a)
      (φ.toSliceManifold ht hn c) < ENNReal.ofReal (R / 3)},
    (isOpen_lt hcont continuous_const).mem_nhds ?_, fun b hb c hc => ?_⟩
  · change riemannianEDistOf _ _ _ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hR3
  have hsum : ENNReal.ofReal (R / 3) + ENNReal.ofReal (2 * R / 3) = ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_add hR3.le (by positivity)]
    congr 1
    ring
  have hsum' : ENNReal.ofReal (R / 3) + ENNReal.ofReal (R / 3) = ENNReal.ofReal (2 * R / 3) := by
    rw [← ENNReal.ofReal_add hR3.le hR3.le]
    congr 1
    ring
  -- the slice-metric ball of radius `2R/3` about `ι_φ b` lies in the range of `ι_φ`
  have hsub : riemannianBallOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn b)
      (2 * R / 3) ⊆ range (φ.toSliceManifold ht hn) := fun x hx => hball <| by
    change riemannianEDistOf _ _ _ < _
    calc riemannianEDistOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn a) x
        ≤ riemannianEDistOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn a)
            (φ.toSliceManifold ht hn b) +
          riemannianEDistOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn b) x :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (R / 3) + ENNReal.ofReal (2 * R / 3) := ENNReal.add_lt_add hb hx
      _ = ENNReal.ofReal R := hsum
  have hp : riemannianEDistOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn b)
      (φ.toSliceManifold ht hn c) < ENNReal.ofReal (2 * R / 3) :=
    calc riemannianEDistOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn b)
          (φ.toSliceManifold ht hn c)
        ≤ riemannianEDistOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn b)
            (φ.toSliceManifold ht hn a) +
          riemannianEDistOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn a)
            (φ.toSliceManifold ht hn c) :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (R / 3) + ENNReal.ofReal (R / 3) :=
          ENNReal.add_lt_add (by rw [riemannianEDistOf_comm]; exact hb) hc
      _ = ENNReal.ofReal (2 * R / 3) := hsum'
  obtain ⟨w, hw, hd⟩ := φ.exists_riemannianEDistOf_sliceMetric_eq ht hn b hsub hp
  obtain rfl := φ.injective_toSliceManifold ht hn hw
  exact hd.symm

/-- **Relatively open chart times are left-accumulation times** when `I` is an interval with at
least two points: a regular chart with `t ∈ φ.openTimes` and a nonempty chart manifold forces
`t` to be a left-accumulation time of `I`. Otherwise the space-time point `φ(a, t)` would be
isolated in the natural topology, so `{t}` would be open in the chart interval, which is a
neighbourhood of `t` in `I`; the times of `I` just above `t` exclude this. -/
theorem isLeftAccumulationTime_of_mem_openTimes (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (a : φ.Carrier) :
    IsLeftAccumulationTime I t := by
  by_contra hacc
  have hsing := F.isOpen_singleton_of_not_leftAccumulation (φ.toSpaceTime (a, ⟨t, ht.1⟩)) hacc
  have hpre := hsing.preimage
    (φ.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_right a))
  have hpt : (fun s : φ.times => φ.toSpaceTime (a, s)) ⁻¹' {φ.toSpaceTime (a, ⟨t, ht.1⟩)} =
      {⟨t, ht.1⟩} := by
    ext s
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h => congrArg Prod.snd (φ.injective_toSpaceTime h), fun h => h ▸ rfl⟩
  change IsOpen ((fun s : φ.times => φ.toSpaceTime (a, s)) ⁻¹'
    {φ.toSpaceTime (a, ⟨t, ht.1⟩)}) at hpre
  rw [hpt] at hpre
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hpre ⟨t, ht.1⟩ rfl
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 ht.2
  obtain ⟨s, hs, hst⟩ := hIn.exists_ne t
  have htI : t ∈ I := φ.times_subset ht.1
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · -- a time of `I` below `t`: then `t` is a left-accumulation time
    refine hacc fun η hη => ⟨max s (t - η / 2), hI.out hs htI ⟨le_max_left _ _, ?_⟩, ?_, ?_⟩
    · exact max_le hlt.le (by linarith)
    · exact lt_max_of_lt_right (by linarith)
    · exact max_lt hlt (by linarith)
  · -- a time of `I` above `t` close to `t` lies in the chart interval, against `{t}` open there
    set r := min s (t + min δ ε / 2) with hr
    have hmin : 0 < min δ ε := lt_min hδ hε
    have htr : t < r := lt_min hgt (by linarith)
    have hrs : r ≤ t + min δ ε / 2 := min_le_right _ _
    have hrI : r ∈ I := hI.out htI hs ⟨htr.le, min_le_left _ _⟩
    have hdist : dist r t < min δ ε := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    have hrφ : r ∈ φ.times :=
      hεs ⟨Metric.mem_ball.2 (hdist.trans_le (min_le_right _ _)), hrI⟩
    have h := hδs (show (⟨r, hrφ⟩ : φ.times) ∈ Metric.ball ⟨t, ht.1⟩ δ from
      Metric.mem_ball.2 (hdist.trans_le (min_le_left _ _)))
    exact htr.ne' (congrArg Subtype.val (mem_singleton_iff.1 h))

end RegularChart

namespace SliceManifold

/-- **The point of the metric-flow slice `X_t` underlying a point of the slice manifold** (R-FB3
advisory A3): the slice point of the underlying space-time point, cast along its time `t`. -/
def toSlice (ht : t ∈ I) (z : SliceManifold F t n) : F.Slice ⟨t, ht⟩ :=
  cast (congrArg F.Slice
      (Subtype.ext z.time_val : ((z : F.regularPart) : F.SpaceTime).time = ⟨t, ht⟩))
    ((z : F.regularPart) : F.SpaceTime).point

/-- On chart points, `toSlice` is the slice map of the chart: `toSlice ht (ι_φ a) = φ_t a`. -/
@[simp] theorem toSlice_toSliceManifold (ht : t ∈ I) (φ : F.RegularChart)
    (htφ : t ∈ φ.openTimes) (hn : φ.dim = n) (a : φ.Carrier) :
    toSlice ht (φ.toSliceManifold htφ hn a) = φ.slice ⟨t, htφ.1⟩ a :=
  rfl

/-- `toSlice` after a slice map of a chart is the slice map of the chart into `X_t`. -/
theorem toSlice_comp_toSliceManifold (ht : t ∈ I) (φ : F.RegularChart)
    (htφ : t ∈ φ.openTimes) (hn : φ.dim = n) :
    toSlice ht ∘ φ.toSliceManifold htφ hn = φ.slice ⟨t, htφ.1⟩ :=
  rfl

/-- The space-time point of a point of the slice manifold is its time `t` with its slice point. -/
theorem mk_toSlice (ht : t ∈ I) (z : SliceManifold F t n) :
    (⟨⟨t, ht⟩, toSlice ht z⟩ : F.SpaceTime) = ((z : F.regularPart) : F.SpaceTime) := by
  obtain ⟨φ, h, a, rfl⟩ := z.exists_eq_toSliceManifold
  rfl

/-- `toSlice` is injective. -/
theorem injective_toSlice (ht : t ∈ I) : Function.Injective (toSlice (F := F) (n := n) ht) :=
  fun z w h => ext (Subtype.ext ((mk_toSlice ht z).symm.trans
    ((congrArg (fun p => (⟨⟨t, ht⟩, p⟩ : F.SpaceTime)) h).trans (mk_toSlice ht w))))

/-- **`toSlice` is continuous** from the subspace topology of the slice manifold to the topology of
`d_t`: on the open image of each slice map it is the slice map of the chart, which is continuous
by Definition 9.11 (3). -/
theorem continuous_toSlice (ht : t ∈ I) : Continuous (toSlice (F := F) (n := n) ht) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨φ, h, a, rfl⟩ := z.exists_eq_toSliceManifold
  have hc : ContinuousAt (toSlice ht ∘ φ.toSliceManifold h.1 h.2) a := by
    rw [toSlice_comp_toSliceManifold]
    exact (φ.continuous_slice _).continuousAt
  exact ((φ.isOpenEmbedding_toSliceManifold h.1 h.2).continuousAt_iff).1 hc

/-- **The distance `d_t` is locally the Riemannian distance of the slice metric** (lane FB-6):
every point of the slice manifold has a neighbourhood on which
`d_t(z, w) = d_{g_t}(z, w)`, `g_t = SliceManifold.metric F t n`. Read in a chart: Definition 9.11
(3) gives `d_t(φ_t b, φ_t c) = d_{g'_{φ,t}}(b, c)` near the chart point, and the slice map
`ι_φ` preserves distances near it (`exists_mem_nhds_riemannianEDistOf_sliceMetric_eq`). -/
theorem exists_mem_nhds_edist_toSlice_eq (ht : t ∈ I) (z : SliceManifold F t n) :
    ∃ U ∈ 𝓝 z, ∀ w₁ ∈ U, ∀ w₂ ∈ U,
      edist (toSlice ht w₁) (toSlice ht w₂) = riemannianEDistOf (metric F t n) w₁ w₂ := by
  obtain ⟨φ, h, a, rfl⟩ := z.exists_eq_toSliceManifold
  obtain ⟨U₀, hU₀, hiso⟩ := φ.localIsometry ⟨t, h.1.1⟩ a
  obtain ⟨U₁, hU₁, hdist⟩ := φ.exists_mem_nhds_riemannianEDistOf_sliceMetric_eq h.1 h.2 a
  refine ⟨φ.toSliceManifold h.1 h.2 '' (U₀ ∩ U₁), ?_, ?_⟩
  · rw [← (φ.isOpenEmbedding_toSliceManifold h.1 h.2).map_nhds_eq a]
    exact image_mem_map (inter_mem hU₀ hU₁)
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
    exact (hiso b hb.1 c hc.1).trans (hdist b hb.2 c hc.2).symm

/-- A positive-dimensional slice manifold lives at left-accumulation times of `I`
(`RegularChart.isLeftAccumulationTime_of_dim_ne_zero`). -/
theorem isLeftAccumulationTime_of_ne_zero (hn : n ≠ 0) (z : SliceManifold F t n) :
    IsLeftAccumulationTime I t := by
  obtain ⟨φ, h, a, -⟩ := z.exists_eq_toSliceManifold
  exact φ.isLeftAccumulationTime_of_dim_ne_zero (by rw [h.2]; exact hn) h.1.1 a

/-- When `I` is an interval with at least two points, a slice manifold lives at left-accumulation
times of `I` (`RegularChart.isLeftAccumulationTime_of_mem_openTimes`). -/
theorem isLeftAccumulationTime_of_ordConnected (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (z : SliceManifold F t n) : IsLeftAccumulationTime I t := by
  obtain ⟨φ, h, a, -⟩ := z.exists_eq_toSliceManifold
  exact φ.isLeftAccumulationTime_of_mem_openTimes hI hIn h.1 a

/-- **`toSlice` is open** onto `(X_t, d_t)` when `t` is a left-accumulation time of `I` (it suffices
that this holds whenever the slice manifold is nonempty): on the image of each slice map it is the
slice map of the chart, which is open (`RegularChart.isOpenMap_slice`). -/
theorem isOpenMap_toSlice (ht : t ∈ I) (hacc : SliceManifold F t n → IsLeftAccumulationTime I t) :
    IsOpenMap (toSlice (F := F) (n := n) ht) := by
  refine isOpenMap_iff_nhds_le.2 fun z => ?_
  obtain ⟨φ, h, a, rfl⟩ := z.exists_eq_toSliceManifold
  have hopen : IsOpenMap (toSlice ht ∘ φ.toSliceManifold h.1 h.2) := by
    rw [toSlice_comp_toSliceManifold]
    exact φ.isOpenMap_slice h.1.1 (hacc (φ.toSliceManifold h.1 h.2 a))
  have hle := hopen.nhds_le a
  rwa [← map_map, (φ.isOpenEmbedding_toSliceManifold h.1 h.2).map_nhds_eq] at hle

/-- **Topology comparison** (lane FB-6): when `t` is a left-accumulation time of `I` (whenever the
slice manifold is nonempty), `toSlice` is an open embedding into `(X_t, d_t)`: the subspace
topology of the slice manifold is the topology of `d_t`, and the slice manifold is `d_t`-open in
`X_t`. -/
theorem isOpenEmbedding_toSlice (ht : t ∈ I)
    (hacc : SliceManifold F t n → IsLeftAccumulationTime I t) :
    IsOpenEmbedding (toSlice (F := F) (n := n) ht) :=
  .of_continuous_injective_isOpenMap (continuous_toSlice ht) (injective_toSlice ht)
    (isOpenMap_toSlice ht hacc)

/-- **Topology comparison in positive dimension**: for `n ≠ 0`, `toSlice` is an open embedding
into `(X_t, d_t)`, with no hypothesis on `t`. -/
theorem isOpenEmbedding_toSlice_of_ne_zero (ht : t ∈ I) (hn : n ≠ 0) :
    IsOpenEmbedding (toSlice (F := F) (n := n) ht) :=
  isOpenEmbedding_toSlice ht (isLeftAccumulationTime_of_ne_zero hn)

/-- **Topology comparison on an interval**: if `I` is an interval with at least two points (the
setting of the regular-part spacetime), `toSlice` is an open embedding into `(X_t, d_t)` in every
dimension. -/
theorem isOpenEmbedding_toSlice_of_ordConnected (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (ht : t ∈ I) : IsOpenEmbedding (toSlice (F := F) (n := n) ht) :=
  isOpenEmbedding_toSlice ht (isLeftAccumulationTime_of_ordConnected hI hIn)

section Measurable

attribute [local instance] borelOf

/-- **`toSlice` is a measurable embedding** (for FB-8), for the Borel structure of the slice
manifold and the measurable structure of `X_t`, when `I` is an interval with at least two points
(so that the slice manifold is σ-compact). -/
theorem measurableEmbedding_toSlice (hI : I.OrdConnected) (hIn : I.Nontrivial) (ht : t ∈ I) :
    MeasurableEmbedding (toSlice (F := F) (n := n) ht) :=
  haveI := sigmaCompactSpace (F := F) (t := t) (n := n) hI hIn
  haveI := borelSpace_borelOf (SliceManifold F t n)
  measurableEmbedding_of_continuous_of_injective_of_sigmaCompact (continuous_toSlice ht)
    (injective_toSlice ht)

end Measurable

end SliceManifold

end Bamler.MetricFlow

end
