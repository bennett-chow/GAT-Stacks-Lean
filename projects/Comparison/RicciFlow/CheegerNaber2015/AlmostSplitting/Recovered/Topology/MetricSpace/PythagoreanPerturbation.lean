/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Stability of the actual Pythagorean discrepancy under endpoint perturbation. -/
open Set
open scoped NNReal
namespace Metric

private theorem abs_sq_sub_sq_le (a b : ℝ) :
    |a ^ 2 - b ^ 2| ≤ (|a| + |b|) * |a - b| := by
  calc
    _ = |a + b| * |a - b| := by rw [← abs_mul]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (abs_add_le a b) (abs_nonneg _)

/-- A scalar Lipschitz bound controls the change in the actual squared-distance
minus squared-scalar-difference expression when both endpoints are moved.
The estimate retains the actual pair lengths and perturbation distances. -/
theorem abs_pythagorean_discrepancy_sub_le_of_lipschitzOnWith
    {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} {S : Set X} {K : ℝ≥0}
    (hf : LipschitzOnWith K f S) {x y x' y' : X}
    (hx : x ∈ S) (hy : y ∈ S) (hx' : x' ∈ S) (hy' : y' ∈ S) :
    |(dist x y ^ 2 - (f y - f x) ^ 2) -
        (dist x' y' ^ 2 - (f y' - f x') ^ 2)| ≤
      (1 + (K : ℝ) ^ 2) * (dist x y + dist x' y') * (dist x x' + dist y y') := by
  have hdist : |dist x y - dist x' y'| ≤ dist x x' + dist y y' :=
    dist_dist_dist_le x y x' y'
  have hmetric : |dist x y ^ 2 - dist x' y' ^ 2| ≤
      (dist x y + dist x' y') * (dist x x' + dist y y') := by
    have h := abs_sq_sub_sq_le (dist x y) (dist x' y')
    simp only [abs_of_nonneg dist_nonneg] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  have hsize : |f y - f x| + |f y' - f x'| ≤
      (K : ℝ) * (dist x y + dist x' y') := by
    have ha := hf.dist_le_mul y hy x hx
    have hb := hf.dist_le_mul y' hy' x' hx'
    simp only [Real.dist_eq, dist_comm y x, dist_comm y' x'] at ha hb
    calc
      _ ≤ (K : ℝ) * dist x y + (K : ℝ) * dist x' y' := add_le_add ha hb
      _ = _ := by ring
  have hdiff : |(f y - f x) - (f y' - f x')| ≤
      (K : ℝ) * (dist x x' + dist y y') := by
    calc
      _ = |(f x' - f x) + (f y - f y')| := by congr 1; ring
      _ ≤ |f x' - f x| + |f y - f y'| := abs_add_le _ _
      _ ≤ (K : ℝ) * dist x' x + (K : ℝ) * dist y y' :=
        add_le_add (hf.dist_le_mul x' hx' x hx) (hf.dist_le_mul y hy y' hy')
      _ = _ := by rw [dist_comm x' x]; ring
  have hscalar : |(f y - f x) ^ 2 - (f y' - f x') ^ 2| ≤
      (K : ℝ) ^ 2 * (dist x y + dist x' y') * (dist x x' + dist y y') := by
    calc
      _ ≤ (|f y - f x| + |f y' - f x'|) * |(f y - f x) - (f y' - f x')| :=
        abs_sq_sub_sq_le _ _
      _ ≤ ((K : ℝ) * (dist x y + dist x' y')) *
          ((K : ℝ) * (dist x x' + dist y y')) :=
        mul_le_mul hsize hdiff (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ = |(dist x y ^ 2 - dist x' y' ^ 2) +
        ((f y' - f x') ^ 2 - (f y - f x) ^ 2)| := by congr 1; ring
    _ ≤ |dist x y ^ 2 - dist x' y' ^ 2| +
        |(f y' - f x') ^ 2 - (f y - f x) ^ 2| := abs_add_le _ _
    _ ≤ (dist x y + dist x' y') * (dist x x' + dist y y') +
        (K : ℝ) ^ 2 * (dist x y + dist x' y') * (dist x x' + dist y y') := by
      rw [abs_sub_comm ((f y' - f x') ^ 2) ((f y - f x) ^ 2)]
      exact add_le_add hmetric hscalar
    _ = _ := by ring
end Metric
