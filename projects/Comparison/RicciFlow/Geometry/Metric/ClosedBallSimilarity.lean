/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.GHSimilarity
import RicciFlow.CheegerNaber2015.Stratification.ModelClosure

/-! Restricting a similarity to corresponding balls and scaling their compact GH distance. -/

noncomputable section

open Set GromovHausdorff
open scoped NNReal

namespace Metric

variable {X A Y B : Type*} [MetricSpace X] [MetricSpace A] [MetricSpace Y] [MetricSpace B]
  {c r s : ℝ}

/-- A similarity gives a bijection of the two exact closed balls at corresponding radii. -/
def closedBallSimilarityEquiv (e : X ≃ A) (hc : 0 < c)
    (he : ∀ x y, dist (e x) (e y) = c * dist x y) (p : X) (hs : s = c * r) :
    closedBall p r ≃ closedBall (e p) s where
  toFun x := ⟨e x, by rw [mem_closedBall, he, hs]; exact mul_le_mul_of_nonneg_left x.property hc.le⟩
  invFun y := ⟨e.symm y, (mul_le_mul_iff_right₀ hc).mp (by
    calc
      c * dist (e.symm y) p = dist y.val (e p) := by rw [← he, e.apply_symm_apply]
      _ ≤ s := y.property
      _ = c * r := hs)⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

theorem closedBallSimilarityEquiv_dist (e : X ≃ A) (hc : 0 < c)
    (he : ∀ x y, dist (e x) (e y) = c * dist x y) (p : X) (hs : s = c * r)
    (x y : closedBall p r) : dist (closedBallSimilarityEquiv e hc he p hs x)
      (closedBallSimilarityEquiv e hc he p hs y) = c * dist x y := he _ _

/-- Simultaneous similarities scale the actual compact closed-ball distance exactly. -/
theorem ghDistClosedBalls_eq_of_similarities [ProperSpace X] [ProperSpace A] [ProperSpace Y]
    [ProperSpace B] {c : ℝ} (hc : 0 < c) (e : X ≃ A) (j : Y ≃ B)
    (he : ∀ x y, dist (e x) (e y) = c * dist x y) (hj : ∀ x y, dist (j x) (j y) = c * dist x y)
    (p : X) (q : Y) (r s : ℝ≥0) (hs : (s : ℝ) = c * r) :
    ghDistClosedBalls (e p) (j q) s = c * ghDistClosedBalls p q r := by
  let : Nonempty (closedBall p r) := ⟨⟨p, mem_closedBall_self r.property⟩⟩
  let : Nonempty (closedBall q r) := ⟨⟨q, mem_closedBall_self r.property⟩⟩
  let : Nonempty (closedBall (e p) s) := ⟨⟨e p, mem_closedBall_self s.property⟩⟩
  let : Nonempty (closedBall (j q) s) := ⟨⟨j q, mem_closedBall_self s.property⟩⟩
  exact ghDist_eq_of_similarities hc (closedBallSimilarityEquiv e hc he p hs)
    (closedBallSimilarityEquiv j hc hj q hs) (closedBallSimilarityEquiv_dist e hc he p hs)
    (closedBallSimilarityEquiv_dist j hc hj q hs)

end Metric
