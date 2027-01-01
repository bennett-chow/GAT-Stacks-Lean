/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Closeds

/-! Point selection from Hausdorff-converging nonempty compact sets. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology

namespace TopologicalSpace.NonemptyCompacts

/-- Every point of a Hausdorff limit is the limit of points of the approximating
compact sets. The selected points attain the distance to their respective sets. -/
theorem exists_tendsto_mem
    {X ι : Type*} [MetricSpace X] {l : Filter ι}
    {K : ι → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hK : Tendsto K l (𝓝 L)) {x : X} (hx : x ∈ L) :
    ∃ y : ι → X, (∀ i, y i ∈ K i) ∧
      (∀ i, dist x (y i) = infDist x (K i)) ∧ Tendsto y l (𝓝 x) := by
  choose y hy hdist using fun i =>
    (K i).isCompact.exists_infDist_eq_dist (K i).nonempty x
  refine ⟨y, hy, fun i => (hdist i).symm, ?_⟩
  have hlim := (lipschitz_infDist_const x).continuous.continuousAt.tendsto.comp hK
  change Tendsto (fun i => infDist x (K i)) l (𝓝 (infDist x (L : Set X))) at hlim
  have hzero : infDist x (L : Set X) = 0 := infDist_zero_of_mem hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [hzero, Function.comp_apply, dist_comm, ← hdist] using hlim

/-- A converging selection from converging compact sets lands in the compact limit. -/
theorem mem_of_tendsto_of_eventually_mem
    {A ι : Type*} [MetricSpace A] {l : Filter ι} [l.NeBot]
    {K : ι → NonemptyCompacts A} {L : NonemptyCompacts A}
    (hK : Tendsto K l (𝓝 L)) {x : ι → A} {z : A} (hx : Tendsto x l (𝓝 z))
    (hmem : ∀ᶠ i in l, x i ∈ K i) : z ∈ L := by
  have h := (lipschitz_infDist.continuous.tendsto (z, L)).comp (hx.prodMk_nhds hK)
  have hzero : Tendsto (fun i => infDist (x i) (K i : Set A)) l (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hmem] with i hi
    exact (infDist_zero_of_mem hi).symm
  exact (L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty).mpr
    (tendsto_nhds_unique h hzero)

end TopologicalSpace.NonemptyCompacts

/-- For converging compact images, every point of the Hausdorff limit is
approached by images of actual source points through the original maps. -/
theorem ContinuousMap.exists_source_tendsto_of_hausdorffDist
    {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    {Z : Type*} [MetricSpace Z] (e : ∀ i, C(X i, Z))
    {l : Filter ι} {L : NonemptyCompacts Z}
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) l (𝓝 0))
    {z : Z} (hz : z ∈ L) :
    ∃ x : ∀ i, X i, Tendsto (fun i => e i (x i)) l (𝓝 z) := by
  let K : ι → NonemptyCompacts Z := fun i =>
    ⟨⟨range (e i), isCompact_range (e i).continuous⟩, range_nonempty _⟩
  have hK : Tendsto K l (𝓝 L) := tendsto_iff_dist_tendsto_zero.mpr hL
  obtain ⟨y, hy, _, ht⟩ := NonemptyCompacts.exists_tendsto_mem hK hz
  choose x hx using hy
  exact ⟨x, ht.congr' (Eventually.of_forall fun i => (hx i).symm)⟩

namespace Metric

/-- A strictly interior limiting point has original source representatives that
stay within the prescribed radius at every index, without another subsequence. -/
theorem exists_source_tendsto_with_distance_bound
    {ι : Type*} (X : ι → Type*) [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)]
    {Z : Type*} [MetricSpace Z] (e : ∀ i, X i → Z) (he : ∀ i, Isometry (e i))
    (o : ∀ i, X i) {l : Filter ι} {L : NonemptyCompacts Z}
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) l (𝓝 0))
    {p z : Z} (hp : Tendsto (fun i => e i (o i)) l (𝓝 p)) (hz : z ∈ L)
    {a : ℝ} (ha : dist z p < a) :
    ∃ x : ∀ i, X i, (∀ i, dist (x i) (o i) ≤ a) ∧
      Tendsto (fun i => e i (x i)) l (𝓝 z) := by
  classical
  let : ∀ i, Nonempty (X i) := fun i => ⟨o i⟩
  obtain ⟨y, hy⟩ := ContinuousMap.exists_source_tendsto_of_hausdorffDist X
    (fun i => ⟨e i, (he i).continuous⟩) hL hz
  have hd : Tendsto (fun i => dist (y i) (o i)) l (𝓝 (dist z p)) :=
    (hy.dist hp).congr fun i => (he i).dist_eq _ _
  have hnear : ∀ᶠ i in l, dist (y i) (o i) ≤ a :=
    (hd.eventually (Iio_mem_nhds ha)).mono fun _ hi => hi.le
  let x (i : ι) := if dist (y i) (o i) ≤ a then y i else o i
  refine ⟨x, ?_, ?_⟩
  · intro i
    dsimp only [x]
    split_ifs with hi
    · exact hi
    · simpa only [dist_self] using dist_nonneg.trans ha.le
  · apply hy.congr'
    filter_upwards [hnear] with i hi
    simp only [x, ite_eq_left hi]
    rfl
end Metric
