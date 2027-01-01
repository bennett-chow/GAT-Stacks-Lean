/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product

/-! # Affineness of the Euclidean factor along almost minimizing product segments -/

noncomputable section

open Set Metric WithLp

namespace Metric

/-- The weighted square error of the horizontal coordinate along a triple
is bounded by an expression in the three ambient product distances alone.
On a minimizing segment at parameter t that expression vanishes. -/
theorem scalar_affine_sq_le_product_distances {Y : Type*} [PseudoMetricSpace Y]
    (x c y : WithLp 2 (ℝ × Y)) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (c.fst - ((1 - t) * x.fst + t * y.fst)) ^ 2 ≤
      (1 - t) * dist x c ^ 2 + t * dist c y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  have hdist := (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr
    (dist_triangle x.snd c.snd y.snd)
  have htrans : 0 ≤ (1 - t) * dist x.snd c.snd ^ 2 + t * dist c.snd y.snd ^ 2 -
      t * (1 - t) * dist x.snd y.snd ^ 2 := by
    calc
      0 ≤ ((1 - t) * dist x.snd c.snd - t * dist c.snd y.snd) ^ 2 := sq_nonneg _
      _ = (1 - t) * dist x.snd c.snd ^ 2 + t * dist c.snd y.snd ^ 2 -
          t * (1 - t) * (dist x.snd c.snd + dist c.snd y.snd) ^ 2 := by ring
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hdist
        (mul_nonneg ht (sub_nonneg.mpr ht1))) _
  rw [prod_dist_sq_eq_of_L2 x c, prod_dist_sq_eq_of_L2 c y, prod_dist_sq_eq_of_L2 x y]
  simp only [Real.dist_eq, sq_abs]
  linarith only [htrans]

/-- Perturbing each of the three distances of a product triangle by at
most η yields an explicit error in the scalar affine identity. -/
theorem scalar_affine_sq_le_of_product_distortion {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (x c y : X) (F : X → WithLp 2 (ℝ × Y))
    {B η t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hη : 0 ≤ η)
    (hB : ∀ a ∈ ({x, c, y} : Set X), ∀ b ∈ ({x, c, y} : Set X), dist a b ≤ B)
    (hd : ∀ a ∈ ({x, c, y} : Set X), ∀ b ∈ ({x, c, y} : Set X),
      |dist (F a) (F b) - dist a b| ≤ η) :
    ((F c).fst - ((1 - t) * (F x).fst + t * (F y).fst)) ^ 2 ≤
      (1 - t) * dist x c ^ 2 + t * dist c y ^ 2 - t * (1 - t) * dist x y ^ 2 +
        2 * η * (2 * B + η) := by
  let err := η * (2 * B + η)
  have hE : 0 ≤ err := by
    have hb := (dist_nonneg (x := x) (y := x)).trans (hB x (by simp) x (by simp))
    dsimp [err]; positivity
  have hsq (a : X) (ha : a ∈ ({x, c, y} : Set X))
      (b : X) (hb : b ∈ ({x, c, y} : Set X)) :
      |dist (F a) (F b) ^ 2 - dist a b ^ 2| ≤ err := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    rw [mul_comm]
    apply mul_le_mul (hd a ha b hb) _ (add_nonneg dist_nonneg dist_nonneg) hη
    linarith [(abs_le.mp (hd a ha b hb)).2, hB a ha b hb]
  have hxc := (abs_le.mp (hsq x (by simp) c (by simp))).2
  have hcy := (abs_le.mp (hsq c (by simp) y (by simp))).2
  have hxy := (abs_le.mp (hsq x (by simp) y (by simp))).1
  have hcoef : t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg t]
  have hpos := sub_nonneg.mpr ht1
  apply (scalar_affine_sq_le_product_distances (F x) (F c) (F y) ht ht1).trans
  have hh := mul_le_mul_of_nonneg_left hxy (mul_nonneg ht hpos)
  have h1 := mul_le_mul_of_nonneg_left hxc hpos
  have h2 := mul_le_mul_of_nonneg_left hcy ht
  have h3 := mul_le_mul_of_nonneg_right hcoef hE
  change _ ≤ _ + 2 * η * (2 * B + η)
  rw [mul_assoc 2 η (2 * B + η)]
  change _ ≤ _ + 2 * err
  linarith only [hh, h1, h2, h3]

end Metric
