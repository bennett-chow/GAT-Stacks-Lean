/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Lifting distances and small closed balls through an open-ball submetry. -/

open Set Function
namespace Metric
variable {A X : Type*} [MetricSpace A] [MetricSpace X] (F : A → X)

/-- A map onto each corresponding open ball cannot increase distances. -/
theorem dist_le_of_image_ball (h : ∀ a r, 0 < r → F '' ball a r = ball (F a) r)
    (a b : A) : dist (F a) (F b) ≤ dist a b := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hb : b ∈ ball a (dist a b + ε) := by rw [mem_ball, dist_comm]; linarith
  have hm := (h a (dist a b + ε) (add_pos_of_nonneg_of_pos dist_nonneg hε)) ▸
    (mem_image_of_mem F hb)
  exact (dist_comm (F b) (F a)) ▸ (show dist (F b) (F a) < dist a b + ε from hm)

/-- A proper source realizes the distance from each specified lift to every target fiber. -/
theorem exists_exact_lift_of_image_ball [ProperSpace A]
    (h : ∀ a r, 0 < r → F '' ball a r = ball (F a) r) (a : A) (y : X) :
    ∃ b, F b = y ∧ dist a b = dist (F a) y := by
  let Z := F ⁻¹' {y}
  have hL : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun s t => by
    simpa using dist_le_of_image_ball F h s t
  have near (ε : ℝ) (hε : 0 < ε) : ∃ b ∈ Z, dist a b < dist (F a) y + ε := by
    have hy : y ∈ ball (F a) (dist (F a) y + ε) := by rw [mem_ball, dist_comm]; linarith
    rw [← h a _ (add_pos_of_nonneg_of_pos dist_nonneg hε)] at hy
    obtain ⟨b, hb, e⟩ := hy
    exact ⟨b, e, (dist_comm b a) ▸ hb⟩
  obtain ⟨z, hz, _⟩ := near 1 zero_lt_one
  obtain ⟨b, hb, heq⟩ := (isClosed_singleton.preimage hL.continuous).exists_infDist_eq_dist
    (show Z.Nonempty from ⟨z,hz⟩) a
  have hfy : F b = y := hb
  refine ⟨b, hb, le_antisymm ?_ (hfy ▸ dist_le_of_image_ball F h a b)⟩
  rw [← heq]
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨w, hw, hs⟩ := near ε hε
  exact (infDist_le_dist_of_mem hw).trans_lt hs

/-- A uniform separation between distinct lifts gives a centered isometry of small closed balls. -/
theorem exists_closedBall_isometry_of_separated_lifts [ProperSpace A]
    (h : ∀ a r, 0 < r → F '' ball a r = ball (F a) r) {L r : ℝ} (hr : 0 ≤ r) (hL : 4 * r < L)
    (hsep : ∀ u v, F u = F v → u ≠ v → L ≤ dist u v) (a : A) :
    ∃ e : closedBall a r ≃ᵢ closedBall (F a) r,
      (e ⟨a, mem_closedBall_self hr⟩).val = F a := by
  let f := fun x : closedBall a r => (⟨F x, (dist_le_of_image_ball F h _ _).trans x.property⟩ :
    closedBall (F a) r)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    obtain ⟨w, hw, hd⟩ := exists_exact_lift_of_image_ball F h x (F y)
    have hxy : dist x.val y.val ≤ 2 * r := by
      linarith [dist_triangle_right x.val y.val a, (show dist x.val a ≤ r from x.property),
        (show dist y.val a ≤ r from y.property)]
    have hshort := dist_le_of_image_ball F h x.val y.val
    have hw' : w = y.val := by
      by_contra hh
      have hl := hsep w y.val hw hh
      linarith [dist_triangle_left w y.val x.val]
    exact ((congrArg (dist x.val) hw').symm.trans hd).symm
  have hsur : Surjective f := by
    intro y
    obtain ⟨b, hb, hd⟩ := exists_exact_lift_of_image_ball F h a y
    have hba : b ∈ closedBall a r := by
      rw [mem_closedBall, dist_comm, hd, dist_comm]; exact y.property
    exact ⟨⟨b,hba⟩, Subtype.ext hb⟩
  exact ⟨⟨Equiv.ofBijective f ⟨hf.injective, hsur⟩, hf⟩, rfl⟩

end Metric
