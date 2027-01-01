/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The transverse quadratic distance invariant under successive coordinate translations. -/

noncomputable section
namespace RicciFlow.Geometry
open WithLp
open scoped RealInnerProductSpace
/-- The transverse quadratic distance defect is stable under one actual
approximate coordinate translation at each endpoint. This is the vector
invariant needed to compose different coordinate flows. -/
theorem abs_quadratic_fiber_defect_change_le
    {M : Type*} [PseudoMetricSpace M] {k : ℕ}
    (u : M → EuclideanSpace ℝ (Fin k)) (j : Fin k) (x y x' y' : M)
    {t s B εx εy κ : ℝ}
    (hx : ‖u x' - u x - t • PiLp.single 2 j 1‖ ≤ εx)
    (hy : ‖u y' - u y - s • PiLp.single 2 j 1‖ ≤ εy)
    (hnew : ‖u x' - u y'‖ ≤ B)
    (hold : ‖u x - u y + (t - s) • PiLp.single 2 j 1‖ ≤ B)
    (hP : |dist x' y' ^ 2 / 2 - dist x y ^ 2 / 2 -
      (t - s) * (u x j - u y j) - (t - s) ^ 2 / 2| ≤ κ) :
    |(dist x' y' ^ 2 - ‖u x' - u y'‖ ^ 2) -
      (dist x y ^ 2 - ‖u x - u y‖ ^ 2)| ≤ 2 * κ + 2 * B * (εx + εy) := by
  let v := u x - u y
  let w := u x' - u y'
  let a : EuclideanSpace ℝ (Fin k) := (t - s) • PiLp.single 2 j 1
  have hvec : w - (v + a) =
      (u x' - u x - t • PiLp.single 2 j 1) -
        (u y' - u y - s • PiLp.single 2 j 1) := by
    dsimp only [w, v, a]
    rw [sub_smul]
    abel
  have herr : ‖w - (v + a)‖ ≤ εx + εy := by
    rw [hvec]
    exact (norm_sub_le _ _).trans (add_le_add hx hy)
  have hε : 0 ≤ εx + εy := (norm_nonneg _).trans herr
  have hdiff : |‖w‖ - ‖v + a‖| ≤ εx + εy := (abs_norm_sub_norm_le _ _).trans herr
  have hsq : |‖w‖ ^ 2 - ‖v + a‖ ^ 2| ≤ 2 * B * (εx + εy) := by
    rw [show ‖w‖ ^ 2 - ‖v + a‖ ^ 2 = (‖w‖ - ‖v + a‖) * (‖w‖ + ‖v + a‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ (εx + εy) * (‖w‖ + ‖v + a‖) :=
        mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ ≤ (εx + εy) * (2 * B) := mul_le_mul_of_nonneg_left
        (by change ‖u x' - u y'‖ + ‖u x - u y + (t - s) • PiLp.single 2 j 1‖ ≤ 2 * B
            linarith only [hnew, hold]) hε
      _ = _ := by ring
  have hidentity : ‖v + a‖ ^ 2 = ‖v‖ ^ 2 +
      2 * (t - s) * (u x j - u y j) + (t - s) ^ 2 := by
    dsimp only [a]
    rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp only [RCLike.conj_to_real, one_mul, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, sq_abs, v, PiLp.sub_apply]
    ring
  have hsqBounds := abs_le.mp hsq
  have hPBounds := abs_le.mp hP
  change |(dist x' y' ^ 2 - ‖w‖ ^ 2) - (dist x y ^ 2 - ‖v‖ ^ 2)| ≤ _
  apply abs_le.mpr
  constructor <;> nlinarith only [hsqBounds.1, hsqBounds.2, hPBounds.1, hPBounds.2, hidentity]
/-- The transverse quadratic invariant telescopes along a finite sequence
of coordinate directions and independent endpoint times. -/
theorem abs_quadratic_fiber_defect_change_le_sum
    {M : Type*} [PseudoMetricSpace M] {k : ℕ}
    (u : M → EuclideanSpace ℝ (Fin k)) (N : ℕ) (j : ℕ → Fin k)
    (x y : ℕ → M) (t s B εx εy κ : ℕ → ℝ)
    (hx : ∀ i < N, ‖u (x (i + 1)) - u (x i) - t i • PiLp.single 2 (j i) 1‖ ≤ εx i)
    (hy : ∀ i < N, ‖u (y (i + 1)) - u (y i) - s i • PiLp.single 2 (j i) 1‖ ≤ εy i)
    (hnew : ∀ i < N, ‖u (x (i + 1)) - u (y (i + 1))‖ ≤ B i)
    (hold : ∀ i < N, ‖u (x i) - u (y i) + (t i - s i) • PiLp.single 2 (j i) 1‖ ≤ B i)
    (hP : ∀ i < N, |dist (x (i + 1)) (y (i + 1)) ^ 2 / 2 -
      dist (x i) (y i) ^ 2 / 2 - (t i - s i) * (u (x i) (j i) - u (y i) (j i)) -
      (t i - s i) ^ 2 / 2| ≤ κ i) :
    |(dist (x N) (y N) ^ 2 - ‖u (x N) - u (y N)‖ ^ 2) -
      (dist (x 0) (y 0) ^ 2 - ‖u (x 0) - u (y 0)‖ ^ 2)| ≤
      ∑ i ∈ Finset.range N, (2 * κ i + 2 * B i * (εx i + εy i)) := by
  let F := fun i => dist (x i) (y i) ^ 2 - ‖u (x i) - u (y i)‖ ^ 2
  have hh := dist_le_range_sum_of_dist_le (f := F) N
    (d := fun i => 2 * κ i + 2 * B i * (εx i + εy i)) (by
      intro i hi
      rw [dist_comm, Real.dist_eq]
      exact abs_quadratic_fiber_defect_change_le u (j i) _ _ _ _
        (hx i hi) (hy i hi) (hnew i hi) (hold i hi) (hP i hi))
  simpa only [F, Real.dist_eq, abs_sub_comm] using hh
end RicciFlow.Geometry
