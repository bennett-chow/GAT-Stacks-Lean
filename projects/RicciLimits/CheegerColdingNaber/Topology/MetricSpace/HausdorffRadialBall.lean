/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.HausdorffSelection
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Sequences

/-! Exact inner-ball convergence from radial truncation in the original source spaces. -/
noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology
namespace Metric

/-- Radial truncation in each original source controls exact-radius inner balls
through the same embeddings and along every original index. -/
theorem tendsto_hausdorff_closedBall_image_of_radial_truncation
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, X i → Z) (he : ∀ i, Isometry (e i)) (x : ∀ i, X i)
    (L : NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (z : Z) (hx : Tendsto (fun i => e i (x i)) atTop (𝓝 z))
    {r : ℝ} (hr : 0 ≤ r)
    (hrad : ∀ i (y : X i), ∃ w : X i,
      dist w (x i) ≤ r ∧ dist w y ≤ max (dist y (x i) - r) 0) :
    Tendsto (fun i => hausdorffDist (e i '' closedBall (x i) r)
      ((L : Set Z) ∩ closedBall z r)) atTop (𝓝 0) := by
  classical
  let : ∀ i, Nonempty (X i) := fun i => ⟨x i⟩
  let B (i : ℕ) : NonemptyCompacts Z :=
    ⟨⟨range (e i), isCompact_range (he i).continuous⟩, range_nonempty _⟩
  have hB : Tendsto B atTop (𝓝 L) := tendsto_iff_dist_tendsto_zero.mpr hL
  have hzL : z ∈ L := NonemptyCompacts.mem_of_tendsto_of_eventually_mem hB hx
    (Eventually.of_forall fun i => mem_range_self (x i))
  let D (i : ℕ) : NonemptyCompacts Z :=
    ⟨⟨e i '' closedBall (x i) r, isClosed_closedBall.isCompact.image (he i).continuous⟩,
      ⟨e i (x i), mem_image_of_mem _ (mem_closedBall_self hr)⟩⟩
  let T : NonemptyCompacts Z := ⟨⟨(L : Set Z) ∩ closedBall z r,
    L.isCompact.inter_right isClosed_closedBall⟩, ⟨z, hzL, mem_closedBall_self hr⟩⟩
  suffices hD : Tendsto D atTop (𝓝 T) from tendsto_iff_dist_tendsto_zero.mp hD
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨K, φ, hφ, hK⟩ := CompactSpace.tendsto_subseq (fun n => D (ns n))
  refine ⟨φ, ?_⟩
  have hindex := hns.comp hφ.tendsto_atTop
  have hKeq : K = T := by
    apply NonemptyCompacts.ext
    apply Subset.antisymm
    · intro y hy
      obtain ⟨ys, hys, _, hyconv⟩ := NonemptyCompacts.exists_tendsto_mem hK hy
      have hyn (i : ℕ) : ys i ∈ B (ns (φ i)) := by
        obtain ⟨v, _, hv⟩ := hys i
        exact ⟨v, hv⟩
      have hyL := NonemptyCompacts.mem_of_tendsto_of_eventually_mem
        (hB.comp hindex) hyconv (Eventually.of_forall hyn)
      refine ⟨hyL, ?_⟩
      apply le_of_tendsto (hyconv.dist (hx.comp hindex))
      apply Eventually.of_forall
      intro i
      obtain ⟨v, hv, hvy⟩ := hys i
      simp only [Function.comp_apply]
      rw [← hvy, (he _).dist_eq]
      exact hv
    · rintro y ⟨hyL, hyr⟩
      obtain ⟨ys, hyconv⟩ := ContinuousMap.exists_source_tendsto_of_hausdorffDist X
        (fun i => ⟨e i, (he i).continuous⟩) hL hyL
      choose ws hwr hwy using fun i => hrad i (ys i)
      have hd : Tendsto (fun i => dist (ys i) (x i)) atTop (𝓝 (dist y z)) :=
        (hyconv.dist hx).congr fun i => (he i).dist_eq _ _
      have herr : Tendsto (fun i => max (dist (ys i) (x i) - r) 0) atTop (𝓝 0) := by
        have hh := (hd.sub_const r).max (tendsto_const_nhds (x := (0 : ℝ)))
        simpa only [max_eq_right (sub_nonpos.mpr (show dist y z ≤ r from hyr))] using hh
      have hclose : Tendsto (fun i => dist (e i (ys i)) (e i (ws i))) atTop (𝓝 0) := by
        apply squeeze_zero (fun _ => dist_nonneg) _ herr
        intro i
        rw [(he i).dist_eq, dist_comm]
        exact hwy i
      have hwconv : Tendsto (fun i => e i (ws i)) atTop (𝓝 y) := hyconv.congr_dist hclose
      exact NonemptyCompacts.mem_of_tendsto_of_eventually_mem hK (hwconv.comp hindex)
        (Eventually.of_forall fun i => ⟨ws (ns (φ i)), hwr _, rfl⟩)
  rwa [← hKeq]
end Metric
