/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Basic
import RicciFlow.CheegerJiangNaber.Necks.TauBounds

/-! Actual neck-ball separation transfers to disjoint coordinate balls. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- A positive-radius center cannot lie in another center's disjoint neck
ball. This controls the other radius by the actual center distance without
assuming a geodesic midpoint or a global positive radius minimum. -/
theorem scaled_radius_le_dist_of_positive_center (N : NeckGeometry n k δ η p)
    (x : N.centers) (y : PositiveRadiusCenter N.centers N.radius) (hxy : x ≠ y.1) :
    (neckTau n : ℝ) ^ 2 * N.radius x ≤ dist (x : X) (y.1 : X) := by
  have hy : (y.1 : X) ∈ ball (y.1 : X) ((neckTau n : ℝ) ^ 2 * N.radius y.1) :=
    mem_ball_self (mul_pos (sq_pos_of_pos (by exact_mod_cast neckTau_pos n)) y.property)
  have hn : (y.1 : X) ∉ ball (x : X) ((neckTau n : ℝ) ^ 2 * N.radius x) :=
    fun hx => Set.disjoint_left.mp (N.disjoint hxy) hx hy
  simpa only [mem_ball, not_lt, dist_comm] using hn

/-- A lower distance bound for an actual coordinate map and the disjoint
neck balls give disjoint small coordinate balls. Injective center selection
prevents repeated atoms. The scalar radius budget is explicit. -/
theorem coordinate_balls_disjoint_of_lower_dist (N : NeckGeometry n k δ η p)
    {ι : Type*} (x : ι → PositiveRadiusCenter N.centers N.radius)
    (hx : Function.Injective x) {Y : Type*} [MetricSpace Y] (f : X → Y)
    {L c : ℝ} (hL : 0 < L) (hbudget : 2 * L * c ≤ (neckTau n : ℝ) ^ 2)
    (hlower : ∀ i j, dist ((x i).1 : X) ((x j).1 : X) ≤
      L * dist (f (x i).1) (f (x j).1)) :
    Pairwise fun i j => Disjoint (ball (f (x i).1) (c * N.radius (x i).1))
      (ball (f (x j).1) (c * N.radius (x j).1)) := by
  intro i j hij
  have hxy : (x i).1 ≠ (x j).1 := fun h => hij (hx (Subtype.ext h))
  have hi := N.scaled_radius_le_dist_of_positive_center (x i).1 (x j) hxy
  have hj := N.scaled_radius_le_dist_of_positive_center (x j).1 (x i) hxy.symm
  rw [dist_comm ((x j).1 : X) ((x i).1 : X)] at hj
  have hsum : 0 ≤ (N.radius (x i).1 : ℝ) + N.radius (x j).1 := by positivity
  have hb := mul_le_mul_of_nonneg_right hbudget hsum
  have hsep : c * N.radius (x i).1 + c * N.radius (x j).1 ≤
      dist (f (x i).1) (f (x j).1) := by
    nlinarith [hlower i j]
  apply Set.disjoint_left.mpr
  intro w hwi hwj
  have hwi' : dist (f (x i).1) w < c * N.radius (x i).1 := by
    simpa only [mem_ball, dist_comm] using hwi
  have hwj' : dist w (f (x j).1) < c * N.radius (x j).1 := hwj
  have ht := (dist_triangle (f (x i).1) w (f (x j).1)).trans_lt (add_lt_add hwi' hwj')
  exact (not_lt_of_ge hsep) ht

/-- The actual fixed factor tau_n cubed satisfies the separation budget for
a coordinate map with lower distance loss at most two. -/
theorem neck_coordinate_balls_disjoint (N : NeckGeometry n k δ η p) (hn : 0 < n)
    {ι : Type*} (x : ι → PositiveRadiusCenter N.centers N.radius)
    (hx : Function.Injective x) {Y : Type*} [MetricSpace Y] (f : X → Y)
    (hlower : ∀ i j, dist ((x i).1 : X) ((x j).1 : X) ≤
      2 * dist (f (x i).1) (f (x j).1)) :
    Pairwise fun i j => Disjoint
      (ball (f (x i).1) ((neckTau n : ℝ) ^ 3 * N.radius (x i).1))
      (ball (f (x j).1) ((neckTau n : ℝ) ^ 3 * N.radius (x j).1)) := by
  have hτle := neckTau_lt_one_div_thousand hn
  have hb : 2 * 2 * (neckTau n : ℝ) ^ 3 ≤ (neckTau n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (neckTau n : ℝ))
      (show 0 ≤ 1 - 4 * (neckTau n : ℝ) by linarith)]
  exact N.coordinate_balls_disjoint_of_lower_dist x hx f (by norm_num) hb hlower

end CheegerJiangNaber.NeckGeometry
