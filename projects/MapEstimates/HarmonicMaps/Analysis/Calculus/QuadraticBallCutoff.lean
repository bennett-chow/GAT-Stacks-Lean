/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The quadratic cutoff of a ball, its Lipschitz constant and closed support. -/
noncomputable section
variable {E : Type*} [NormedAddCommGroup E]

/-- The nonnegative quadratic cutoff of a ball. -/
def quadraticBallCutoff (b : E) (q : ℝ) (x : E) : ℝ :=
  max (1 - ‖x - b‖ ^ 2 / q ^ 2) 0

private theorem quadraticBallCutoff_eq_min (b x : E) {q : ℝ} (hq : 0 < q) :
    quadraticBallCutoff b q x = 1 - (min ‖x - b‖ q) ^ 2 / q ^ 2 := by
  have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq
  by_cases hx : ‖x - b‖ ≤ q
  · rw [min_eq_left hx]
    apply max_eq_left
    have hsq := pow_le_pow_left₀ (norm_nonneg (x - b)) hx 2
    have hdiv : ‖x - b‖ ^ 2 / q ^ 2 ≤ 1 := (div_le_iff₀ hq2).mpr (by simpa using hsq)
    linarith
  · rw [min_eq_right (le_of_not_ge hx)]
    have hsq := pow_le_pow_left₀ hq.le (le_of_not_ge hx) 2
    have hdiv : 1 ≤ ‖x - b‖ ^ 2 / q ^ 2 := (le_div_iff₀ hq2).mpr (by simpa using hsq)
    rw [quadraticBallCutoff, max_eq_right (by linarith)]
    field_simp [hq.ne']
    norm_num

/-- The quadratic cutoff is globally Lipschitz with constant two over the radius. -/
theorem lipschitzWith_quadraticBallCutoff (b : E) {q : ℝ} (hq : 0 < q) :
    LipschitzWith ⟨2 / q, by positivity⟩ (quadraticBallCutoff b q) := by
  have hdist : LipschitzWith 1 (fun x : E => ‖x - b‖) := by
    simpa only [dist_eq_norm] using LipschitzWith.dist_left b
  have hmin := hdist.min_const q
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [quadraticBallCutoff_eq_min b x hq, quadraticBallCutoff_eq_min b y hq]
  change |(1 - (min ‖x - b‖ q) ^ 2 / q ^ 2) -
    (1 - (min ‖y - b‖ q) ^ 2 / q ^ 2)| ≤ (2 / q) * dist x y
  let A := min ‖x - b‖ q
  let B := min ‖y - b‖ q
  have hA0 : 0 ≤ A := le_min (norm_nonneg _) hq.le
  have hB0 : 0 ≤ B := le_min (norm_nonneg _) hq.le
  have hsum : A + B ≤ 2 * q := by
    have hA : A ≤ q := min_le_right _ _
    have hB : B ≤ q := min_le_right _ _
    linarith
  have hdiff : |A - B| ≤ dist x y := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hmin.dist_le_mul x y
  have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq
  calc
    _ = |A - B| * (A + B) / q ^ 2 := by
      change |(1 - A ^ 2 / q ^ 2) - (1 - B ^ 2 / q ^ 2)| = _
      rw [show (1 - A ^ 2 / q ^ 2) - (1 - B ^ 2 / q ^ 2) =
        -((A - B) * (A + B)) / q ^ 2 by ring]
      rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (add_nonneg hA0 hB0),
        abs_of_pos hq2]
    _ ≤ dist x y * (2 * q) / q ^ 2 := div_le_div_of_nonneg_right
      (mul_le_mul hdiff hsum (add_nonneg hA0 hB0) (dist_nonneg : 0 ≤ dist x y)) hq2.le
    _ = (2 / q) * dist x y := by field_simp [hq.ne']

/-- The closed support lies in the closed ball of the cutoff radius. -/
theorem tsupport_quadraticBallCutoff_subset_closedBall (b : E) {q : ℝ} (hq : 0 < q) :
    tsupport (quadraticBallCutoff b q) ⊆ Metric.closedBall b q := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hn
  have hsq := pow_le_pow_left₀ hq.le (le_of_lt (lt_of_not_ge hn)) 2
  have hdiv : 1 ≤ ‖x - b‖ ^ 2 / q ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hq)).mpr (by simpa using hsq)
  exact hx (by unfold quadraticBallCutoff; exact max_eq_right (by linarith))
