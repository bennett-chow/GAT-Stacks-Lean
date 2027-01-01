/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Geometry.DisjointBallRadiusSum

/-! Cardinality of separated Euclidean configurations from their actual
canonical volumes and disjoint equal-radius balls. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace EuclideanSpace

/-- Positive separation for points in a bounded Euclidean ball gives a
rank-dimensional cardinality bound, including rank zero. The points are
indexed directly, so separation itself rules out repeated images. -/
theorem card_le_of_separated_bounded {k : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → EuclideanSpace ℝ (Fin k)) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hbound : ∀ i, ‖f i‖ < r)
    (hsep : Pairwise fun i j => 2 * s ≤ dist (f i) (f j)) :
    (Fintype.card ι : ℝ≥0∞) ≤ ENNReal.ofReal (((r + s) / s) ^ k) := by
  have hdis : Pairwise fun i j => Disjoint (ball (f i) s) (ball (f j) s) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have hi : dist (f i) z < s := by simpa only [mem_ball, dist_comm] using hzi
    have hj : dist z (f j) < s := hzj
    have ht := dist_triangle (f i) z (f j)
    have hd := hsep hij
    linarith
  have hsub (i : ι) : ball (f i) s ⊆ ball 0 (r + s) := by
    intro z hz
    have ht := (dist_triangle z (f i) 0).trans_lt
      (add_lt_add (show dist z (f i) < s from hz)
        (show dist (f i) 0 < r by simpa using hbound i))
    simpa only [mem_ball, add_comm] using ht
  have h := radius_sum_le_of_disjoint_balls f (fun _ => 1)
    (fun _ => by norm_num) hs (add_pos hr hs) 0
    (by simpa only [mul_one] using hdis) (by simpa only [mul_one] using hsub)
  simpa using h

end EuclideanSpace
