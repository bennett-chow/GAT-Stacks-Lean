/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-! # A common spatial anchor from separate continuity alone

This is the Baire step in the interior-smoothness argument for the literal
heat-coordinate test. It assumes no moment and no joint continuity.
-/
open Set Filter Metric TopologicalSpace
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Inside every nonempty chart ball, separate continuity supplies a smaller
ball with compactly contained closure and one bound valid for all times on
the prescribed compact band. The ambient Baire hypothesis holds for Euclidean
chart spaces. -/
theorem exists_uniformly_bounded_spatial_anchor
    {T X : Type*} [TopologicalSpace T] [MetricSpace X] [BaireSpace X]
    {K : Set T} (hK : IsCompact K) (Y : T → X → ℝ) (p : X) {R : ℝ} (hR : 0 < R)
    (ht : ∀ x ∈ ball p R, ContinuousOn (fun t => Y t x) K)
    (hx : ∀ t ∈ K, ContinuousOn (Y t) (ball p R)) :
    ∃ z : X, ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ closedBall z r ⊆ ball p R ∧
      ∀ t ∈ K, ∀ x ∈ closedBall z r, |Y t x| ≤ B := by
  classical
  let D := ball p R
  let : Nonempty D := ⟨⟨p, mem_ball_self hR⟩⟩
  let : BaireSpace D := isOpen_ball.baireSpace
  let F : ℕ → Set D := fun n => ⋂ t : K, {x | |Y t.val x.val| ≤ (n : ℝ)}
  have hclosed (n : ℕ) : IsClosed (F n) := isClosed_iInter fun t =>
    isClosed_le
      ((hx t.val t.property).comp_continuous continuous_subtype_val (fun x => x.property)).abs
      continuous_const
  have hcover : ⋃ n, F n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨A, hA⟩ := hK.bddAbove_image (ht x.val x.property).abs
    obtain ⟨n, hn⟩ := exists_nat_gt A
    exact mem_iUnion.mpr ⟨n, mem_iInter.mpr (fun t =>
      (hA ⟨t.val, t.property, rfl⟩).trans hn.le)⟩
  obtain ⟨n, x, hxF⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let V : Set X := Subtype.val '' interior (F n)
  have hV : IsOpen V := isOpen_ball.isOpenMap_subtype_val _ isOpen_interior
  have hxV : x.val ∈ V := ⟨x, hxF, rfl⟩
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hxV)
  have hsmall : closedBall x.val (s / 2) ⊆ V :=
    (closedBall_subset_ball (by linarith : s / 2 < s)).trans hball
  refine ⟨x.val, s / 2, (n : ℝ) + 1, by positivity, by positivity, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hsmall hy
    exact z.property
  · intro t htK y hy
    obtain ⟨z, hz, rfl⟩ := hsmall hy
    have hb := mem_iInter.mp (interior_subset hz) ⟨t, htK⟩
    exact hb.trans (by linarith)

end RicciFlow.VolumeDichotomy
