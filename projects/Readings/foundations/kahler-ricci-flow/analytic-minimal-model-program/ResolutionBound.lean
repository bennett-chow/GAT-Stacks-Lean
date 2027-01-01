/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ResolutionEnergy

/-! # From the Laplacian inequality to a uniform bound -/

open Real

namespace MeasureTheory.HasScalarEnergy

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {z D G : X → ℝ} {q S A : ℝ}

/-- One of the two factors in the square of the half power can
be paid for by the factor p−1 in Green's identity. -/
theorem power_cost {p W I : ℝ} (hp : 2 ≤ p) (hw : 0 ≤ W)
    (hi : 0 ≤ I) (test : (p - 1) * W ≤ A * I) :
    (p / 2) ^ 2 * W + I ≤ (A + 1) * (p / 2) * I := by
  have half : 1 ≤ p / 2 := by linarith
  calc
    _ ≤ p / 2 * ((p - 1) * W) + p / 2 * I := by
      rw [sq, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) hw) (by linarith))
        (le_mul_of_one_le_left hi half)
    _ ≤ p / 2 * (A * I) + p / 2 * I :=
      add_le_add_left (mul_le_mul_of_nonneg_left test (by linarith)) _
    _ = _ := by ring

/-- At p = 2 q^k, the energy and the lower order term cost at most
S (A+1) q^k times the p-th moment. -/
theorem moment_gain (h : HasScalarEnergy μ z D G q S) (hs : 0 ≤ S) (hq : 1 < q)
    (ha : 0 ≤ A) (lap : ∀ x, -A ≤ D x) (k : ℕ) :
    (∫ x, z x ^ (2 * q ^ (k + 1)) ∂μ) ^ (1 / q) ≤
      S * (A + 1) * q ^ k * (∫ x, z x ^ (2 * q ^ k) ∂μ) := by
  let p := 2 * q ^ k
  have hp : 2 ≤ p := by
    unfold p
    linarith [one_le_pow₀ hq.le (n := k)]
  have nz (x : X) := zero_le_one.trans (h.lower x)
  have estimate := power_cost hp
    (integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (nz x) _) (h.nonneg x))
    (integral_nonneg fun x => Real.rpow_nonneg (nz x) _) (h.power_test ha lap hp)
  rw [show 2 * q ^ (k + 1) = p * q by unfold p; rw [pow_succ]; ring]
  refine (h.half_power p).trans ((mul_le_mul_of_nonneg_left estimate hs).trans ?_)
  unfold p
  exact le_of_eq (by ring)

variable [μ.IsOpenPosMeasure]

/-- The explicit estimate for a single metric. For a family only S,
A, q and the square integral need uniform control. -/
theorem pointwise (h : HasScalarEnergy μ z D G q S) (hs : 1 ≤ S) (hq : 1 < q)
    (ha : 0 ≤ A) (lap : ∀ x, -A ≤ D x) (x : X) :
    z x ≤ Real.exp (Real.powerRemainder (S * (A + 1)) q 0) *
      Real.sqrt (∫ y, z y ^ 2 ∂μ) := by
  have hq0 : 0 < q := by linarith
  refine continuous_le_of_linear_moment_gain h.continuous
    (fun y => zero_le_one.trans (h.lower y)) (one_le_mul_of_one_le_of_one_le hs (by linarith))
    hq ?_ (h.moment_gain (zero_le_one.trans hs) hq ha lap) x
  intro k
  have cont : Continuous (fun y => z y ^ (2 * q ^ k)) :=
    (Real.continuous_rpow_const (by positivity)).comp h.continuous
  exact cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- For a nonpositive normalized potential w use z = 1 − w. The
constant in the bound is independent of the resolution parameter. -/
theorem normalized_potential {w : X → ℝ}
    (h : HasScalarEnergy μ (fun y => 1 - w y) D G q S)
    (hs : 1 ≤ S) (hq : 1 < q) (ha : 0 ≤ A) (lap : ∀ x, -A ≤ D x)
    {B : ℝ} (square : (∫ y, (1 - w y) ^ 2 ∂μ) ≤ B) (x : X) :
    |w x| ≤ Real.exp (Real.powerRemainder (S * (A + 1)) q 0) * Real.sqrt B - 1 := by
  have bound := (h.pointwise hs hq ha lap x).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt square) (Real.exp_pos _).le)
  have neg : w x ≤ 0 := by linarith [h.lower x]
  rw [abs_of_nonpos neg]
  linarith

end MeasureTheory.HasScalarEnergy
