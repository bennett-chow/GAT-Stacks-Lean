/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product

/-! Actual Euclidean product-distance control from two scalar comparisons. -/
open scoped ENNReal
namespace Metric

/-- Two Pythagorean comparisons through actual zero-level points control the
distance of the specified map into the canonical Euclidean metric product.
The transverse factor uses its actual ambient distance. -/
theorem abs_dist_sub_prod_dist_le_of_pythagorean_errors
    {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (x y x' y' : X)
    (hx' : f x' = 0) (hy' : f y' = 0) {ε₁ ε₂ : ℝ}
    (h₁ : |(dist x y ^ 2 - (f y - f x) ^ 2) -
      (dist x y' ^ 2 - (f y' - f x) ^ 2)| ≤ ε₁)
    (h₂ : |(dist y' x ^ 2 - (f x - f y') ^ 2) -
      (dist y' x' ^ 2 - (f x' - f y') ^ 2)| ≤ ε₂) :
    |dist x y - dist (WithLp.toLp 2 (f x, (⟨x', hx'⟩ : {z : X // f z = 0})))
        (WithLp.toLp 2 (f y, (⟨y', hy'⟩ : {z : X // f z = 0})))| ≤
      Real.sqrt (ε₁ + ε₂) := by
  let A := (dist x y ^ 2 - (f y - f x) ^ 2) -
    (dist x y' ^ 2 - (f y' - f x) ^ 2)
  let B := (dist y' x ^ 2 - (f x - f y') ^ 2) -
    (dist y' x' ^ 2 - (f x' - f y') ^ 2)
  let D := dist (WithLp.toLp 2 (f x, (⟨x', hx'⟩ : {z : X // f z = 0})))
        (WithLp.toLp 2 (f y, (⟨y', hy'⟩ : {z : X // f z = 0})))
  have hD : 0 ≤ D := dist_nonneg
  have hid : dist x y ^ 2 - D ^ 2 = A + B := by
    dsimp only [D]
    rw [WithLp.prod_dist_sq_eq_of_L2]
    change dist x y ^ 2 - (dist (f x) (f y) ^ 2 + dist x' y' ^ 2) = A + B
    rw [Real.dist_eq, sq_abs]
    dsimp only [A, B]
    rw [hx', hy', dist_comm y' x, dist_comm y' x']
    ring
  have habs : |dist x y ^ 2 - D ^ 2| ≤ ε₁ + ε₂ := by
    rw [hid]
    exact (abs_add_le A B).trans (add_le_add h₁ h₂)
  have hsquare : (dist x y - D) ^ 2 ≤ ε₁ + ε₂ := by
    rcases le_total D (dist x y) with hle | hle
    · have hp := mul_nonneg hD (sub_nonneg.mpr hle)
      have hu := (abs_le.mp habs).2
      nlinarith
    · have hp := mul_nonneg (dist_nonneg (x := x) (y := y)) (sub_nonneg.mpr hle)
      have hl := (abs_le.mp habs).1
      nlinarith
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsquare
end Metric
