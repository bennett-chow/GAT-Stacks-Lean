/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.L2Product

/-! Quantitative diameters and threefold confinement for thin Euclidean product boxes. -/

open Set Metric
namespace WithLp

/-- Euclidean product distance is bounded by the sum of the coordinate distances. -/
theorem prod_dist_le_sum_of_L2 {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x y : WithLp 2 (X × Y)) : dist x y ≤ dist x.fst y.fst + dist x.snd y.snd := by
  apply (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mp
  rw [prod_dist_sq_eq_of_L2]
  nlinarith [mul_nonneg (dist_nonneg (x := x.fst) (y := y.fst))
    (dist_nonneg (x := x.snd) (y := y.snd))]

/-- The diameter bound uses the sum of the two halfwidths, with no aspect-ratio loss. -/
theorem prod_dist_lt_of_mem_box {Y : Type*} [PseudoMetricSpace Y]
    (x y : WithLp 2 (ℝ × Y)) (a L r : ℝ) (q : Y)
    (hx : x.fst ∈ Ioo (a - L) (a + L) ∧ x.snd ∈ ball q r)
    (hy : y.fst ∈ Ioo (a - L) (a + L) ∧ y.snd ∈ ball q r) :
    dist x y < 2 * L + 2 * r := by
  have hf : dist x.fst y.fst < 2 * L := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
  have hs : dist x.snd y.snd < 2 * r := by
    have H := dist_triangle x.snd q y.snd
    rw [dist_comm q y.snd] at H
    linarith [show dist x.snd q < r from hx.2, show dist y.snd q < r from hy.2]
  exact (prod_dist_le_sum_of_L2 x y).trans_lt (add_lt_add hf hs)

/-- An explicit distortion threshold makes the triangle-excess enlargement smaller
than the transverse scale. The source segment point must belong to the distortion domain. -/
theorem prod_mem_threefold_box_of_distortion
    {M Y : Type*} [PseudoMetricSpace M] [PseudoMetricSpace Y]
    (F : M → WithLp 2 (ℝ × Y)) (S : Set M) {ε L r : ℝ}
    (hε : 0 ≤ ε) (hr : 0 < r) (hrL : r ≤ L) (hsmall : ε < r ^ 2 / (12 * L))
    (hdist : ∀ u ∈ S, ∀ v ∈ S, |dist u v - dist (F u) (F v)| ≤ ε)
    (x z y : M) (hxS : x ∈ S) (hzS : z ∈ S) (hyS : y ∈ S)
    (hseg : dist x z + dist z y = dist x y) (a : ℝ) (q : Y)
    (hx : (F x).fst ∈ Ioo (a - L) (a + L) ∧ (F x).snd ∈ ball q r)
    (hy : (F y).fst ∈ Ioo (a - L) (a + L) ∧ (F y).snd ∈ ball q r) :
    (F z).fst ∈ Ioo (a - 3 * L) (a + 3 * L) ∧ (F z).snd ∈ ball q (3 * r) := by
  have hL : 0 < L := hr.trans_le hrL
  have hep : ε * (12 * L) < r ^ 2 := (lt_div_iff₀ (by positivity)).mp hsmall
  have hr2 : r ^ 2 ≤ L ^ 2 := (sq_le_sq₀ hr.le hL.le).mpr hrL
  have heL : ε < L := by nlinarith
  have hd : dist (F x) (F y) < 4 * L :=
    (prod_dist_lt_of_mem_box (F x) (F y) a L r q hx hy).trans_le (by linarith)
  have hp : 0 ≤ 3 * ε * (2 * dist (F x) (F y) + 3 * ε) := by positivity
  have hs := Real.sq_sqrt hp
  have hs0 := Real.sqrt_nonneg (3 * ε * (2 * dist (F x) (F y) + 3 * ε))
  have hm : 3 * ε * (2 * dist (F x) (F y) + 3 * ε) ≤ 33 * ε * L := by
    have H := mul_le_mul_of_nonneg_left (show 2 * dist (F x) (F y) + 3 * ε ≤
      11 * L by linarith) (show 0 ≤ 3 * ε by positivity)
    nlinarith
  have herror : Real.sqrt (3 * ε * (2 * dist (F x) (F y) + 3 * ε)) / 2 < r := by
    nlinarith [sq_nonneg r]
  obtain ⟨hf, ht⟩ := prod_mem_box_of_distortion F S hε hdist x z y hxS hzS hyS
    hseg (a - L) (a + L) r q hx hy
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith [hf.1]
  · linarith [hf.2]
  · exact ball_subset_ball (by linarith) ht
end WithLp
