/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith

/-! # A fixed neighborhood in the images of all late physical chart cores -/
noncomputable section
open Set Filter Metric Topology
namespace RicciFlow.VolumeDichotomy

/-- Uniform positional convergence on a compact chart core suffices to cover a fixed
neighborhood of each interior point. Distances are measured after embedding the target
in the ambient slice. Openness is needed only for the images of the interiors. -/
theorem closedChart_fixed_neighborhood_in_late_images
    {M V X : Type*} [TopologicalSpace M] [TopologicalSpace V] [T2Space V]
    [LocallyConnectedSpace V] [MetricSpace X] (e : V → X) (emb : IsEmbedding e)
    (K : Set M) (cK : IsCompact K) (b : M → V) (cb : ContinuousOn b K) (one : InjOn b K)
    (a : ℕ → M → V) (conv : TendstoUniformlyOn (fun i => e ∘ a i) (e ∘ b) atTop K)
    (reg : ∀ᶠ i in atTop, ContinuousOn (a i) K ∧ IsOpen (a i '' interior K))
    {p : M} (hp : p ∈ interior K) :
    ∃ W : Set V, IsOpen W ∧ b p ∈ W ∧ ∀ᶠ i in atTop, W ⊆ a i '' interior K := by
  let F := K \ interior K
  have compact : IsCompact ((e ∘ b) '' F) :=
    (cK.diff isOpen_interior).image_of_continuousOn
      (emb.continuous.comp_continuousOn (cb.mono sdiff_subset))
  have miss : e (b p) ∈ ((e ∘ b) '' F)ᶜ := by
    rintro ⟨y,hy,same⟩
    exact hy.2 ((one hy.1 (interior_subset hp) (emb.injective same)) ▸ hp)
  obtain ⟨δ,pos,sep⟩ := Metric.isOpen_iff.mp compact.isClosed.isOpen_compl _ miss
  have small : 0 < δ / 3 := by linarith
  have nb := emb.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (e (b p)) small)
  obtain ⟨W,⟨ow,wp,connected⟩,inside⟩ :=
    (LocallyConnectedSpace.open_connected_basis (b p)).mem_iff.mp nb
  have center : Tendsto (fun i => a i p) atTop (𝓝 (b p)) :=
    emb.isInducing.tendsto_nhds_iff.mpr (conv.tendsto_at (interior_subset hp))
  refine ⟨W,ow,wp,?_⟩
  filter_upwards [reg,Metric.tendstoUniformlyOn_iff.mp conv (δ/3) small,
    center.eventually (ow.mem_nhds wp)] with i good close hit
  apply connected.isPreconnected.subset_of_closure_inter_subset good.2
    ⟨a i p,hit,p,hp,rfl⟩
  rintro y ⟨lim,hy⟩
  have inK : y ∈ a i '' K := closure_minimal (image_mono interior_subset)
    (cK.image_of_continuousOn good.1).isClosed lim
  obtain ⟨x,hx,rfl⟩ := inK
  refine ⟨x,?_,rfl⟩
  by_contra bad
  have near : dist (e (a i x)) (e (b p)) < δ/3 := inside hy
  have err : dist (e (b x)) (e (a i x)) < δ/3 := close x hx
  have inBall : e (b x) ∈ ball (e (b p)) δ := by
    exact lt_of_le_of_lt (dist_triangle _ (e (a i x)) _) (by linarith)
  exact (sep inBall) ⟨x,⟨hx,bad⟩,rfl⟩

end RicciFlow.VolumeDichotomy
