/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.GromovHausdorff
import RicciFlow.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Marked convergence from common regular cores

All ambient topologies and metric structures are explicit. The geometric producers
remain hypotheses; the target modulus and the completed marked estimate are conclusions.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Metric

/-- The specified metric induces the specified ambient topology. -/
def CompatibleTopology {X : Type*} (τ : TopologicalSpace X) (d : MetricSpace X) : Prop :=
  d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = τ

/-- The actual modulus of one target metric with respect to the other, including empty targets. -/
def targetDistanceModulus {Y : Type*} (r δ : MetricSpace Y) (h : ℝ) : ℝ :=
  sSup (insert 0 {v : ℝ | ∃ y z : Y, r.dist y z ≤ max h 0 ∧ v = δ.dist y z})

/-- The actual ambient marked distortion on a core, with value zero for an empty core. -/
def markedCoreError {X Y : Type*} (d : MetricSpace X) (δ : MetricSpace Y)
    (π : X → Y) (K : Set X) : ℝ :=
  sSup (insert 0 ((fun p : X × X => |d.dist p.1 p.2 - δ.dist (π p.1) (π p.2)|) '' (K ×ˢ K)))

/-- Every completed source point has a core point at strictly smaller distance than the radius. -/
def IsStrictNet {X : Type*} (d : MetricSpace X) (K : Set X) (η : ℝ) : Prop :=
  ∀ x : X, ∃ k ∈ K, d.dist x k < η

private theorem compact_of_compatible {Y : Type*} (τ : TopologicalSpace Y)
    (m : MetricSpace Y) (hm : CompatibleTopology τ m) (hY : @CompactSpace Y τ) :
    @CompactSpace Y m.toUniformSpace.toTopologicalSpace :=
  Eq.mp (congrArg (fun t : TopologicalSpace Y => @CompactSpace Y t) hm.symm) hY

private theorem targetModulus_bddAbove {Y : Type*} (r δ : MetricSpace Y)
    (hY : @CompactSpace Y δ.toUniformSpace.toTopologicalSpace) (h : ℝ) :
    BddAbove (insert 0 {v : ℝ | ∃ y z : Y, r.dist y z ≤ max h 0 ∧ v = δ.dist y z}) := by
  let : MetricSpace Y := δ
  let : CompactSpace Y := hY
  refine ⟨diam (univ : Set Y), ?_⟩
  intro v hv
  rcases mem_insert_iff.mp hv with rfl | ⟨y, z, _, rfl⟩
  · exact diam_nonneg
  · exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y) (mem_univ z)

/-- The native target modulus is nonnegative. -/
theorem targetDistanceModulus_nonneg {Y : Type*} (r δ : MetricSpace Y)
    (hY : @CompactSpace Y δ.toUniformSpace.toTopologicalSpace) (h : ℝ) :
    0 ≤ targetDistanceModulus r δ h :=
  le_csSup (targetModulus_bddAbove r δ hY h) (mem_insert _ _)

/-- Increasing the ambient radius increases the native target modulus. -/
theorem targetDistanceModulus_monotone {Y : Type*} (r δ : MetricSpace Y)
    (hY : @CompactSpace Y δ.toUniformSpace.toTopologicalSpace) :
    Monotone (targetDistanceModulus r δ) := by
  intro a b hab
  apply csSup_le_csSup (targetModulus_bddAbove r δ hY b) (insert_nonempty _ _)
  intro v hv
  rcases mem_insert_iff.mp hv with rfl | ⟨y, z, hdist, rfl⟩
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨y, z, hdist.trans (max_le_max_right 0 hab), rfl⟩

/-- The native target modulus vanishes at radius zero. -/
@[simp] theorem targetDistanceModulus_zero {Y : Type*} (r δ : MetricSpace Y)
    (hY : @CompactSpace Y δ.toUniformSpace.toTopologicalSpace) :
    targetDistanceModulus r δ 0 = 0 := by
  apply le_antisymm _ (targetDistanceModulus_nonneg r δ hY 0)
  apply csSup_le (insert_nonempty _ _)
  intro v hv
  rcases mem_insert_iff.mp hv with rfl | ⟨y, z, hdist, rfl⟩
  · exact le_rfl
  · have hzero : r.dist y z = 0 := by
      apply le_antisymm
      · simpa only [max_self] using hdist
      · let : MetricSpace Y := r
        exact dist_nonneg
    have he : y = z := r.eq_of_dist_eq_zero hzero
    subst z
    exact le_of_eq (δ.dist_self y)

/-- The actual target distance is controlled by the native modulus at its ambient distance. -/
theorem dist_le_targetDistanceModulus {Y : Type*} (r δ : MetricSpace Y)
    (hY : @CompactSpace Y δ.toUniformSpace.toTopologicalSpace) (y z : Y) :
    δ.dist y z ≤ targetDistanceModulus r δ (r.dist y z) :=
  le_csSup (targetModulus_bddAbove r δ hY _)
    (mem_insert_of_mem _ ⟨y, z, le_max_left _ _, rfl⟩)

/-- Compactness and the original common topology make the native target modulus tend to zero. -/
theorem tendsto_targetDistanceModulus_zero {Y : Type*} (τ : TopologicalSpace Y)
    (r δ : MetricSpace Y) (hr : CompatibleTopology τ r) (hδ : CompatibleTopology τ δ)
    (hY : @CompactSpace Y τ) :
    Tendsto (targetDistanceModulus r δ) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
  have hc : @Continuous Y Y r.toUniformSpace.toTopologicalSpace
      δ.toUniformSpace.toTopologicalSpace id := by
    rw [hr, hδ]
    exact @continuous_id Y τ
  have huc : @UniformContinuous Y Y r.toUniformSpace δ.toUniformSpace id :=
    @CompactSpace.uniformContinuous_of_continuous Y Y r.toUniformSpace δ.toUniformSpace
      (compact_of_compatible τ r hr hY) id hc
  have hb := compact_of_compatible τ δ hδ hY
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨ρ, hρ, hpair⟩ := (@Metric.uniformContinuous_iff Y Y r.toPseudoMetricSpace
    δ.toPseudoMetricSpace id).mp huc (ε / 2) (half_pos hε)
  refine ⟨ρ, hρ, ?_⟩
  intro h hh hd
  have hh0 : 0 ≤ h := hh
  have hlt : h < ρ := by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hh0] using hd
  have hle : targetDistanceModulus r δ h ≤ ε / 2 := by
    apply csSup_le (insert_nonempty _ _)
    intro v hv
    rcases mem_insert_iff.mp hv with rfl | ⟨y, z, hyz, rfl⟩
    · exact (half_pos hε).le
    · have hyz' : r.dist y z < ρ := by
        rw [max_eq_left hh0] at hyz
        exact hyz.trans_lt hlt
      exact (hpair hyz').le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (targetDistanceModulus_nonneg r δ hb h)]
  exact hle.trans_lt (half_lt_self hε)

/-- An actual continuous marking extends a uniform regular-pair distortion bound at fixed time. -/
theorem marked_distortion_le_of_dense {X Y : Type*}
    (τX : TopologicalSpace X) (τY : TopologicalSpace Y)
    (d : MetricSpace X) (ρ : MetricSpace Y) (π : X → Y) (U : Set X)
    (hd : CompatibleTopology τX d) (hρ : CompatibleTopology τY ρ)
    (hU : @Dense X τX U) (hπ : @Continuous X Y τX τY π) (B : ℝ)
    (h : ∀ u ∈ U, ∀ v ∈ U, |d.dist u v - ρ.dist (π u) (π v)| ≤ B) :
    ∀ x x' : X, |d.dist x x' - ρ.dist (π x) (π x')| ≤ B := by
  let : MetricSpace X := d
  let : MetricSpace Y := ρ
  let : TopologicalSpace X := d.toUniformSpace.toTopologicalSpace
  let : TopologicalSpace Y := ρ.toUniformSpace.toTopologicalSpace
  have hU' : Dense U := by
    change @Dense X d.toUniformSpace.toTopologicalSpace U
    rw [hd]
    exact hU
  have hπ' : Continuous π := by
    change @Continuous X Y d.toUniformSpace.toTopologicalSpace
      ρ.toUniformSpace.toTopologicalSpace π
    rw [hd, hρ]
    exact hπ
  intro x x'
  refine hU'.denseRange_val.induction_on₂ ?_ ?_ x x'
  · exact isClosed_le (continuous_dist.sub
      ((hπ'.comp continuous_fst).dist (hπ'.comp continuous_snd))).abs continuous_const
  · intro u v
    exact h u u.property v v.property

/-- An actual continuous marking extends its horizontal bound from the dense regular locus. -/
theorem horizontal_dist_le_of_dense {X Y : Type*}
    (τX : TopologicalSpace X) (τY : TopologicalSpace Y)
    (d : MetricSpace X) (ρ : MetricSpace Y) (π : X → Y) (U : Set X)
    (hd : CompatibleTopology τX d) (hρ : CompatibleTopology τY ρ)
    (hU : @Dense X τX U) (hπ : @Continuous X Y τX τY π) (C : ℝ)
    (h : ∀ u ∈ U, ∀ v ∈ U, ρ.dist (π u) (π v) ≤ C * d.dist u v) :
    ∀ x x' : X, ρ.dist (π x) (π x') ≤ C * d.dist x x' := by
  let : MetricSpace X := d
  let : MetricSpace Y := ρ
  let : TopologicalSpace X := d.toUniformSpace.toTopologicalSpace
  let : TopologicalSpace Y := ρ.toUniformSpace.toTopologicalSpace
  have hU' : Dense U := by
    change @Dense X d.toUniformSpace.toTopologicalSpace U
    rw [hd]
    exact hU
  have hπ' : Continuous π := by
    change @Continuous X Y d.toUniformSpace.toTopologicalSpace
      ρ.toUniformSpace.toTopologicalSpace π
    rw [hd, hρ]
    exact hπ
  intro x x'
  refine hU'.denseRange_val.induction_on₂ ?_ ?_ x x'
  · exact isClosed_le ((hπ'.comp continuous_fst).dist (hπ'.comp continuous_snd))
      (continuous_const.mul continuous_dist)
  · intro u v
    exact h u u.property v v.property

private theorem markedCoreError_bddAbove {X Y : Type*}
    (d : MetricSpace X) (δ : MetricSpace Y) (π : X → Y) (K : Set X)
    (hK : @IsCompact X d.toUniformSpace.toTopologicalSpace K)
    (hπ : @Continuous X Y d.toUniformSpace.toTopologicalSpace
      δ.toUniformSpace.toTopologicalSpace π) :
    BddAbove (insert 0
      ((fun p : X × X => |d.dist p.1 p.2 - δ.dist (π p.1) (π p.2)|) '' (K ×ˢ K))) := by
  let : MetricSpace X := d
  let : MetricSpace Y := δ
  exact ((hK.prod hK).bddAbove_image
    (continuous_dist.sub ((hπ.comp continuous_fst).dist (hπ.comp continuous_snd))).abs.continuousOn
    ).insert 0

/-- The native core error is nonnegative for a compact core and continuous marking. -/
theorem markedCoreError_nonneg {X Y : Type*}
    (d : MetricSpace X) (δ : MetricSpace Y) (π : X → Y) (K : Set X)
    (hK : @IsCompact X d.toUniformSpace.toTopologicalSpace K)
    (hπ : @Continuous X Y d.toUniformSpace.toTopologicalSpace
      δ.toUniformSpace.toTopologicalSpace π) : 0 ≤ markedCoreError d δ π K :=
  le_csSup (markedCoreError_bddAbove d δ π K hK hπ) (mem_insert _ _)

/-- The actual error on any two core points is bounded by the native compact-core supremum. -/
theorem markedDistortion_le_coreError {X Y : Type*}
    (d : MetricSpace X) (δ : MetricSpace Y) (π : X → Y) (K : Set X)
    (hK : @IsCompact X d.toUniformSpace.toTopologicalSpace K)
    (hπ : @Continuous X Y d.toUniformSpace.toTopologicalSpace
      δ.toUniformSpace.toTopologicalSpace π) (x x' : X) (hx : x ∈ K) (hx' : x' ∈ K) :
    |d.dist x x' - δ.dist (π x) (π x')| ≤ markedCoreError d δ π K :=
  le_csSup (markedCoreError_bddAbove d δ π K hK hπ)
    (mem_insert_of_mem _ ⟨(x, x'), ⟨hx, hx'⟩, rfl⟩)

/-- A genuine pairwise core error bound controls its native supremum. -/
theorem markedCoreError_le {X Y : Type*}
    (d : MetricSpace X) (δ : MetricSpace Y) (π : X → Y) (K : Set X)
    (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x ∈ K, ∀ x' ∈ K, |d.dist x x' - δ.dist (π x) (π x')| ≤ ε) :
    markedCoreError d δ π K ≤ ε := by
  apply csSup_le (insert_nonempty _ _)
  intro v hv
  rcases mem_insert_iff.mp hv with rfl | ⟨⟨x, x'⟩, ⟨hx, hx'⟩, rfl⟩
  · exact hε
  · exact h x hx x' hx'

/-- Source-to-core and target-to-core distances give the actual marked distortion estimate. -/
theorem markedDistortion_le_of_core_net {X Y : Type*}
    (d : MetricSpace X) (r δ : MetricSpace Y) (π : X → Y) (K : Set X)
    (hK : @IsCompact X d.toUniformSpace.toTopologicalSpace K)
    (hπ : @Continuous X Y d.toUniformSpace.toTopologicalSpace
      δ.toUniformSpace.toTopologicalSpace π)
    (hY : @CompactSpace Y δ.toUniformSpace.toTopologicalSpace)
    (C η : ℝ) (hC : 0 ≤ C) (_hη : 0 < η)
    (hhor : ∀ x x' : X, r.dist (π x) (π x') ≤ C * d.dist x x')
    (hnet : IsStrictNet d K η) (x x' : X) :
    |d.dist x x' - δ.dist (π x) (π x')| ≤
      2 * η + markedCoreError d δ π K + 2 * targetDistanceModulus r δ (C * η) := by
  let : MetricSpace X := d
  let : MetricSpace Y := δ
  obtain ⟨k, hk, hxk⟩ := hnet x
  obtain ⟨k', hk', hxk'⟩ := hnet x'
  have hb (y l : X) (hyl : d.dist y l < η) :
      δ.dist (π y) (π l) ≤ targetDistanceModulus r δ (C * η) :=
    (dist_le_targetDistanceModulus r δ hY (π y) (π l)).trans
      (targetDistanceModulus_monotone r δ hY
        ((hhor y l).trans (mul_le_mul_of_nonneg_left hyl.le hC)))
  have hsource : |d.dist x x' - d.dist k k'| ≤ d.dist x k + d.dist x' k' :=
    dist_dist_dist_le x x' k k'
  have htarget : |δ.dist (π k) (π k') - δ.dist (π x) (π x')| ≤
      δ.dist (π x) (π k) + δ.dist (π x') (π k') := by
    rw [abs_sub_comm]
    exact dist_dist_dist_le (π x) (π x') (π k) (π k')
  have hcore := markedDistortion_le_coreError d δ π K hK hπ k k' hk hk'
  have ha := abs_sub_le (d.dist x x') (d.dist k k') (δ.dist (π x) (π x'))
  have hb' := abs_sub_le (d.dist k k') (δ.dist (π k) (π k')) (δ.dist (π x) (π x'))
  have hb1 := hb x k hxk
  have hb2 := hb x' k' hxk'
  linarith

/-- The five upstream geometric outputs for an actual fixed marked family on a late interval. -/
structure MarkedCoreData {X Y : Type*} (τX : TopologicalSpace X) (τY : TopologicalSpace Y)
    (d : ℝ → MetricSpace X) (r δ : MetricSpace Y) (π : X → Y)
    (U G : Set X) (a T C : ℝ) : Prop where
  /-- The late interval is nonempty. -/
  time_nontrivial : a < T
  /-- Every actual source metric has the original ambient topology. -/
  source_topology : ∀ t ∈ Ioo a T, CompatibleTopology τX (d t)
  /-- Every actual source slice is complete in its own metric uniformity. -/
  source_complete : ∀ t ∈ Ioo a T, @CompleteSpace X (d t).toUniformSpace
  /-- The regular locus is dense in the original topology. -/
  regular_dense : @Dense X τX U
  /-- Every good core point is regular. -/
  good_regular : G ⊆ U
  /-- The fixed marking is the actual continuous ambient map. -/
  mark_continuous : @Continuous X Y τX τY π
  /-- The ambient target metric has the original target topology. -/
  target_r_topology : CompatibleTopology τY r
  /-- The incoming target metric has the original target topology. -/
  target_delta_topology : CompatibleTopology τY δ
  /-- The target in its original topology is compact. -/
  target_compact : @CompactSpace Y τY
  /-- The single horizontal constant is nonnegative. -/
  coefficient_nonneg : 0 ≤ C
  /-- One constant controls all regular pairs at every late time. -/
  horizontal : ∀ t ∈ Ioo a T, ∀ u ∈ U, ∀ v ∈ U, r.dist (π u) (π v) ≤ C * (d t).dist u v
  /-- For each radius one fixed compact regular core is a completed net at all late times. -/
  common_cores : ∀ η > 0, ∃ K : Set X,
    K.Nonempty ∧ @IsCompact X τX K ∧ K ⊆ G ∧
      ∀ᶠ t in 𝓝[<] T, IsStrictNet (d t) K η
  /-- Actual ambient distances converge uniformly on each fixed compact good core. -/
  core_convergence : ∀ K : Set X, @IsCompact X τX K → K ⊆ G →
    TendstoUniformlyOn (fun t (p : X × X) => (d t).dist p.1 p.2)
      (fun p => δ.dist (π p.1) (π p.2)) (𝓝[<] T) (K ×ˢ K)

namespace MarkedCoreData
variable {X Y : Type*} {τX : TopologicalSpace X} {τY : TopologicalSpace Y}
variable {d : ℝ → MetricSpace X} {r δ : MetricSpace Y} {π : X → Y}
variable {U G : Set X} {a T C : ℝ}
variable (h : MarkedCoreData τX τY d r δ π U G a T C)
include h

private theorem core_compact (K : Set X) (hK : @IsCompact X τX K)
    (t : ℝ) (ht : t ∈ Ioo a T) : @IsCompact X (d t).toUniformSpace.toTopologicalSpace K := by
  rw [h.source_topology t ht]
  exact hK

private theorem mark_continuous_metric (t : ℝ) (ht : t ∈ Ioo a T) :
    @Continuous X Y (d t).toUniformSpace.toTopologicalSpace
      δ.toUniformSpace.toTopologicalSpace π := by
  rw [h.source_topology t ht, h.target_delta_topology]
  exact h.mark_continuous

/-- The same actual horizontal bound holds on every completed pair at each fixed late time. -/
theorem horizontal_completed (t : ℝ) (ht : t ∈ Ioo a T) (x x' : X) :
    r.dist (π x) (π x') ≤ C * (d t).dist x x' :=
  horizontal_dist_le_of_dense τX τY (d t) r π U (h.source_topology t ht)
    h.target_r_topology h.regular_dense h.mark_continuous C (h.horizontal t ht) x x'

/-- Native supremum errors converge for each fixed compact good core. -/
theorem tendsto_coreError (K : Set X) (hK : @IsCompact X τX K) (hKG : K ⊆ G) :
    Tendsto (fun t => markedCoreError (d t) δ π K) (𝓝[<] T) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT h.time_nontrivial,
    Metric.tendstoUniformlyOn_iff.mp (h.core_convergence K hK hKG) (ε / 2) (half_pos hε)]
    with t ht herr
  have hn := markedCoreError_nonneg (d t) δ π K (h.core_compact K hK t ht)
    (h.mark_continuous_metric t ht)
  have hu : markedCoreError (d t) δ π K ≤ ε / 2 := by
    apply markedCoreError_le _ _ _ _ _ (half_pos hε).le
    intro x hx x' hx'
    have hh := (herr (x, x') ⟨hx, hx'⟩).le
    simpa only [Real.dist_eq, abs_sub_comm] using hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact hu.trans_lt (half_lt_self hε)

/-- A fixed common core gives the actual completed marked estimate at every valid net time. -/
theorem marked_distortion_le (η : ℝ) (hη : 0 < η) (K : Set X)
    (hK : @IsCompact X τX K) (t : ℝ) (ht : t ∈ Ioo a T)
    (hnet : IsStrictNet (d t) K η) (x x' : X) :
    |(d t).dist x x' - δ.dist (π x) (π x')| ≤
      2 * η + markedCoreError (d t) δ π K + 2 * targetDistanceModulus r δ (C * η) :=
  markedDistortion_le_of_core_net (d t) r δ π K (h.core_compact K hK t ht)
    (h.mark_continuous_metric t ht)
    (compact_of_compatible τY δ h.target_delta_topology h.target_compact)
    C η h.coefficient_nonneg hη (h.horizontal_completed t ht) hnet x x'

private theorem exists_small_radius (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ η > 0, 2 * η + 2 * targetDistanceModulus r δ (C * η) < ζ := by
  have hmul : Tendsto (fun η : ℝ => C * η) (𝓝[>] (0 : ℝ)) (𝓝[≥] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [mul_zero] using
        (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
          Tendsto (fun η : ℝ => C * η) (𝓝[>] (0 : ℝ)) (𝓝 (C * 0)))
    · filter_upwards [eventually_mem_nhdsWithin] with η hη
      exact mul_nonneg h.coefficient_nonneg (show 0 < η from hη).le
  have hw := (tendsto_targetDistanceModulus_zero τY r δ h.target_r_topology
    h.target_delta_topology h.target_compact).comp hmul
  have hz : Tendsto (fun η : ℝ => 2 * η + 2 * targetDistanceModulus r δ (C * η))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, zero_add, Function.comp_apply, id_eq] using
      ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 2 |>.add (hw.const_mul 2))
  obtain ⟨η, hη, he⟩ := (eventually_mem_nhdsWithin.and
    (hz.eventually (Iio_mem_nhds hζ))).exists
  exact ⟨η, hη, he⟩

/-- The core is chosen after the final tolerance and radius, and before the late-time threshold. -/
theorem exists_ordered_core (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ η > 0, ∃ K : Set X, K.Nonempty ∧ @IsCompact X τX K ∧ K ⊆ G ∧
      ∃ b ∈ Ioo a T, ∀ t ∈ Ioo b T, IsStrictNet (d t) K η ∧
        2 * η + markedCoreError (d t) δ π K + 2 * targetDistanceModulus r δ (C * η) < ζ ∧
        ∀ x x' : X, |(d t).dist x x' - δ.dist (π x) (π x')| < ζ := by
  obtain ⟨η, hη, hsmall⟩ := h.exists_small_radius (ζ / 2) (half_pos hζ)
  obtain ⟨K, hKn, hK, hKG, hnets⟩ := h.common_cores η hη
  have herror : ∀ᶠ t in 𝓝[<] T, markedCoreError (d t) δ π K < ζ / 2 :=
    (h.tendsto_coreError K hK hKG).eventually (Iio_mem_nhds (half_pos hζ))
  have hevent : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo a T ∧ IsStrictNet (d t) K η ∧
      markedCoreError (d t) δ π K < ζ / 2 :=
    (show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo a T from Ioo_mem_nhdsLT h.time_nontrivial).and
      (hnets.and herror)
  obtain ⟨b₀, hb₀, hsub⟩ :=
    (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset h.time_nontrivial).mp hevent
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hb₀.2
  refine ⟨η, hη, K, hKn, hK, hKG, b, ⟨hb₀.1.trans_lt hb₁, hb₂⟩, ?_⟩
  intro t ht
  obtain ⟨ht', hnet, herr⟩ := hsub ⟨hb₁.trans ht.1, ht.2⟩
  have hbound : 2 * η + markedCoreError (d t) δ π K +
      2 * targetDistanceModulus r δ (C * η) < ζ := by linarith
  exact ⟨hnet, hbound, fun x x' => (h.marked_distortion_le η hη K hK t ht' hnet x x').trans_lt
    hbound⟩

/-- The original marking has full uniform one-sided distance convergence on completed pairs. -/
theorem tendstoUniformly_marked_dist :
    TendstoUniformly (fun t (p : X × X) => (d t).dist p.1 p.2)
      (fun p => δ.dist (π p.1) (π p.2)) (𝓝[<] T) := by
  rw [Metric.tendstoUniformly_iff]
  intro ζ hζ
  obtain ⟨η, hη, K, hKn, hK, hKG, b, hb, ht⟩ := h.exists_ordered_core ζ hζ
  filter_upwards [Ioo_mem_nhdsLT hb.2] with t htime p
  simpa only [Real.dist_eq, abs_sub_comm] using (ht t htime).2.2 p.1 p.2

/-- Every actual fibre, including empty fibres, eventually has arbitrarily small diameter. -/
theorem eventually_diam_fiber_le (ζ : ℝ) (hζ : 0 < ζ) :
    ∀ᶠ t in 𝓝[<] T, ∀ y : Y,
      @Metric.diam X (d t).toPseudoMetricSpace (π ⁻¹' {y}) ≤ ζ := by
  filter_upwards [Metric.tendstoUniformly_iff.mp h.tendstoUniformly_marked_dist ζ hζ]
    with t ht
  let : MetricSpace X := d t
  let : MetricSpace Y := δ
  apply Metric.diam_fiber_le_of_dist_le_add hζ.le
  intro x x'
  have hh : |(d t).dist x x' - δ.dist (π x) (π x')| < ζ := by
    simpa only [Real.dist_eq, abs_sub_comm] using ht (x, x')
  linarith [(abs_lt.mp hh).2]

/-- With compact source and a surjective actual marking, the native GH distance tends to zero. -/
theorem eventually_ghDist_lt (hX : @CompactSpace X τX) (hNX : Nonempty X)
    (hNY : Nonempty Y) (hπ : Function.Surjective π) (ζ : ℝ) (hζ : 0 < ζ) :
    ∀ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ioo a T,
      @GromovHausdorff.ghDist X Y (d t) hNX
        (Eq.mp (congrArg (fun τ : TopologicalSpace X => @CompactSpace X τ)
          (h.source_topology t ht).symm) hX) δ hNY
        (Eq.mp (congrArg (fun τ : TopologicalSpace Y => @CompactSpace Y τ)
          h.target_delta_topology.symm) h.target_compact) < ζ := by
  filter_upwards [Ioo_mem_nhdsLT h.time_nontrivial,
    Metric.tendstoUniformly_iff.mp h.tendstoUniformly_marked_dist ζ hζ] with t ht he
  refine ⟨ht, ?_⟩
  let : MetricSpace X := d t
  let : MetricSpace Y := δ
  let : Nonempty X := hNX
  let : Nonempty Y := hNY
  let : @CompactSpace X (d t).toUniformSpace.toTopologicalSpace :=
    compact_of_compatible τX (d t) (h.source_topology t ht) hX
  let : @CompactSpace Y δ.toUniformSpace.toTopologicalSpace :=
    compact_of_compatible τY δ h.target_delta_topology h.target_compact
  apply lt_of_le_of_lt (GromovHausdorff.ghDist_le_of_surjective_distortion hπ ?_)
    (half_lt_self hζ)
  intro x x'
  simpa only [Real.dist_eq, abs_sub_comm] using (he (x, x')).le

end MarkedCoreData
end Metric
