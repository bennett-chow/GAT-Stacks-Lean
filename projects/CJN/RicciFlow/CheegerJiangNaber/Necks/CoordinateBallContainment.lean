/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.CoordinateBallSeparation

/-! Containment of the actual small coordinate balls in a fixed Euclidean observation ball. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- A positive base radius at most one and actual neck-ball disjointness
bound all tau-cubed coordinate radii by one. No a priori upper bound on every
removed radius is assumed. -/
theorem neck_coordinate_radius_le_one (N : NeckGeometry n k δ η p) (hn : 0 < n)
    (hbase0 : 0 < N.radius ⟨p, N.base_mem⟩)
    (hbase1 : N.radius ⟨p, N.base_mem⟩ ≤ 1) (x : N.centers) :
    (neckTau n : ℝ) ^ 3 * N.radius x ≤ 1 := by
  have hτ0 : 0 < (neckTau n : ℝ) := by exact_mod_cast neckTau_pos n
  have hτ := neckTau_lt_one_div_thousand hn
  by_cases hx : x = ⟨p, N.base_mem⟩
  · rw [hx]
    have hb : (N.radius ⟨p, N.base_mem⟩ : ℝ) ≤ 1 := by exact_mod_cast hbase1
    have ht : (neckTau n : ℝ) ^ 3 ≤ 1 := pow_le_one₀ hτ0.le (by linarith)
    exact (mul_le_mul_of_nonneg_left hb (pow_nonneg hτ0.le 3)).trans (by simpa using ht)
  · have hs := N.scaled_radius_le_dist_of_positive_center x
      ⟨⟨p, N.base_mem⟩, hbase0⟩ hx
    have hd : dist (x : X) p < 2 := N.centers_subset x.property
    have hm := mul_le_mul_of_nonneg_left hs hτ0.le
    have hd' := mul_lt_mul_of_pos_left hd hτ0
    nlinarith

/-- The actual tau-cubed coordinate ball is contained in the radius-five
ball about the base value when its center lies in B_(15/8) and the coordinate
map has the required upper distance bound from the base point. -/
theorem coordinate_ball_subset_ball_five (N : NeckGeometry n k δ η p) (hn : 0 < n)
    (hbase0 : 0 < N.radius ⟨p, N.base_mem⟩)
    (hbase1 : N.radius ⟨p, N.base_mem⟩ ≤ 1)
    {Y : Type*} [MetricSpace Y] (f : X → Y) (x : N.centers)
    (hx : (x : X) ∈ ball p (15 / 8))
    (hupper : dist (f x) (f p) ≤ 2 * dist (x : X) p) :
    ball (f x) ((neckTau n : ℝ) ^ 3 * N.radius x) ⊆ ball (f p) 5 := by
  intro y hy
  have hrad := N.neck_coordinate_radius_le_one hn hbase0 hbase1 x
  have hdist : dist (x : X) p < 15 / 8 := hx
  have hy' : dist y (f x) < (neckTau n : ℝ) ^ 3 * N.radius x := hy
  have ht := dist_triangle y (f x) (f p)
  change dist y (f p) < 5
  linarith

end CheegerJiangNaber.NeckGeometry
