/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.L2ProductBox

/-! A fixed full target cover gives actual source covers and uniform geometric buffers.
The target family is input before the source map, so the same family can be used
at every index of a converging sequence. No continuity of the map is required. -/

open Set Metric WithLp
open scoped ENNReal
namespace Metric

open Classical in
/-- Pull a fixed thin product cover through a bounded-distortion map. The entire
source ball is covered, enlarged preimages stay in a common source buffer, and
both overlap and endpoint comparison domains are controlled. -/
theorem preimage_product_cover_geometry_of_distortion
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (O : WithLp 2 (ℝ × Y)) {ρ L r ε : ℝ}
    (hr : 0 < r) (hrL : r ≤ L) (hLρ : L < ρ / 12)
    (hεL : ε < L)
    (s : Finset (ℝ × Y)) (τ : ℝ × Y → ℝ)
    (hτ : ∀ z ∈ s, τ z ≤ r)
    (hcenters : (s : Set (ℝ × Y)) ⊆
      (Prod.fst '' (ofLp '' closedBall O (9 * ρ / 8))) ×ˢ
        (Prod.snd '' (ofLp '' closedBall O (9 * ρ / 8))))
    (hcover : ofLp '' closedBall O (9 * ρ / 8) ⊆
      ⋃ z ∈ s, Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 (τ z))
    {N : ℝ≥0∞}
    (hover : ∀ p : ℝ × Y,
      ((s.filter (fun z => |z.1 - p.1| ≤ 3 * L ∧ dist z.2 p.2 ≤ 3 * r)).card : ℝ≥0∞) ≤ N)
    (F : X → WithLp 2 (ℝ × Y)) (o : X) (W : Set X)
    (hW : ball o (3 * ρ) ⊆ W) (hFo : F o = O)
    (hdist : ∀ x ∈ W, ∀ y ∈ W, |dist x y - dist (F x) (F y)| ≤ ε) :
    let A := fun z : ℝ × Y => W ∩ (fun x => ofLp (F x)) ⁻¹'
      (Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 (τ z))
    let V := fun z : ℝ × Y => W ∩ (fun x => ofLp (F x)) ⁻¹'
      (Icc (z.1 - 3 * L) (z.1 + 3 * L) ×ˢ closedBall z.2 (3 * r))
    ball o ρ ⊆ ⋃ z ∈ s, A z ∧
      (∀ z ∈ s, A z ⊆ V z ∧ V z ⊆ ball o (3 * ρ) ∧
        (∀ x ∈ A z, ∀ y ∈ A z, dist x y < 5 * L ∧
          dist (F x).snd (F y).snd < 2 * r) ∧
        ∀ x ∈ A z, ball x (6 * L) ⊆ ball o (5 * ρ)) ∧
      ∀ x, ((s.filter (fun z => x ∈ V z)).card : ℝ≥0∞) ≤ N := by
  classical
  dsimp only
  have hL : 0 < L := hr.trans_le hrL
  have hρ : 0 < ρ := by linarith
  have hoW : o ∈ W := hW (mem_ball_self (by positivity))
  have hcenter (z : ℝ × Y) (hz : z ∈ s) :
      dist z.1 O.fst ≤ 9 * ρ / 8 ∧ dist z.2 O.snd ≤ 9 * ρ / 8 := by
    obtain ⟨⟨u, ⟨u', hu', rfl⟩, hu⟩, ⟨v, ⟨v', hv', rfl⟩, hv⟩⟩ := hcenters hz
    constructor
    · rw [← hu]
      exact (WithLp.dist_fst_le u' O).trans hu'
    · rw [← hv]
      exact (WithLp.dist_snd_le v' O).trans hv'
  have hAV (z : ℝ × Y) (hz : z ∈ s) :
      W ∩ (fun x => ofLp (F x)) ⁻¹' (Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 (τ z)) ⊆
        W ∩ (fun x => ofLp (F x)) ⁻¹'
          (Icc (z.1 - 3 * L) (z.1 + 3 * L) ×ˢ closedBall z.2 (3 * r)) := by
    rintro x ⟨hxW, hx, hy⟩
    refine ⟨hxW, ⟨?_, ?_⟩, ?_⟩
    · linarith [hx.1]
    · linarith [hx.2]
    · exact (show dist (F x).snd z.2 < τ z from hy).le.trans (by linarith [hτ z hz])
  have hVball (z : ℝ × Y) (hz : z ∈ s) :
      W ∩ (fun x => ofLp (F x)) ⁻¹'
        (Icc (z.1 - 3 * L) (z.1 + 3 * L) ×ˢ closedBall z.2 (3 * r)) ⊆
          ball o (3 * ρ) := by
    rintro x ⟨hxW, hx, hy⟩
    change (F x).fst ∈ Icc (z.1 - 3 * L) (z.1 + 3 * L) at hx
    have hc := hcenter z hz
    have hfirst : dist (F x).fst z.1 ≤ 3 * L := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hf : dist (F x).fst O.fst ≤ 3 * L + 9 * ρ / 8 :=
      (dist_triangle _ z.1 _).trans (add_le_add hfirst hc.1)
    have ht : dist (F x).snd O.snd ≤ 3 * r + 9 * ρ / 8 :=
      (dist_triangle _ z.2 _).trans (add_le_add hy hc.2)
    have hbound := prod_dist_le_sum_of_L2 (F x) O
    have he := (abs_le.mp (hdist x hxW o hoW)).2
    rw [hFo] at he
    change dist x o < 3 * ρ
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hxW : x ∈ W := hW (ball_subset_ball (by linarith) hx)
    have he := (abs_le.mp (hdist x hxW o hoW)).1
    rw [hFo] at he
    have hxK : F x ∈ closedBall O (9 * ρ / 8) := by
      change dist (F x) O ≤ 9 * ρ / 8
      linarith [show dist x o < ρ from hx]
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcover ⟨F x, hxK, rfl⟩)
    exact mem_iUnion₂.mpr ⟨z, hz, hxW, hxz⟩
  · intro z hz
    refine ⟨hAV z hz, hVball z hz, ?_, ?_⟩
    · rintro x ⟨hxW, hx, hxq⟩ y ⟨hyW, hy, hyq⟩
      have hx' : (F x).snd ∈ ball z.2 r := ball_subset_ball (hτ z hz) hxq
      have hy' : (F y).snd ∈ ball z.2 r := ball_subset_ball (hτ z hz) hyq
      have hd := prod_dist_lt_of_mem_box (F x) (F y) z.1 L r z.2 ⟨hx, hx'⟩ ⟨hy, hy'⟩
      have he := (abs_le.mp (hdist x hxW y hyW)).2
      have ht := dist_triangle (F x).snd z.2 (F y).snd
      rw [dist_comm z.2 (F y).snd] at ht
      exact ⟨by linarith, by
        linarith [show dist (F x).snd z.2 < r from hx',
          show dist (F y).snd z.2 < r from hy']⟩
    · intro x hx y hy
      have hxball := hVball z hz (hAV z hz hx)
      have H := dist_triangle y x o
      change dist y o < 5 * ρ
      linarith [show dist x o < 3 * ρ from hxball, show dist y x < 6 * L from hy]
  · intro x
    apply le_trans ?_ (hover (ofLp (F x)))
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hzs, _, hzfirst, hzsecond⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hzs, ?_, ?_⟩
    · exact abs_le.mpr ⟨by linarith [hzfirst.2], by linarith [hzfirst.1]⟩
    · simpa only [mem_closedBall, dist_comm] using hzsecond
end Metric
