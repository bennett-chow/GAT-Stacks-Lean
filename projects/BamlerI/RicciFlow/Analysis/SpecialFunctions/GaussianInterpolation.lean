/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Gaussian interpolation and absorption with explicit width slack

Two individual Gaussian bounds and a pair bound retain decay in both the
pair separation and the individual distances after enlarging the width.
A linear exponential perturbation can then be absorbed into that slack.
These statements concern real numbers and introduce no geometric inputs.
-/

set_option autoImplicit false
noncomputable section

namespace Real

private theorem le_mul_exp_interpolate {z A a b θ : ℝ}
    (hA : 0 ≤ A) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ha : z ≤ A * exp a) (hb : z ≤ A * exp b) :
    z ≤ A * exp (θ * a + (1 - θ) * b) := by
  by_cases hab : a ≤ b
  · apply ha.trans
    apply mul_le_mul_of_nonneg_left _ hA
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hab)]
  · apply hb.trans
    apply mul_le_mul_of_nonneg_left _ hA
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg hθ (sub_nonneg.mpr (le_of_not_ge hab))]

/-- Interpolating two individual Gaussian bounds with a pair bound retains
the individual squared distances, with the exact coefficient supplied by
the width slack. Distances may be any real numbers; no triangle inequality
is required. Zero values and a zero amplitude are allowed. -/
theorem mul_le_gaussian_of_three_bounds
    {u v A x y d q Q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hq : 0 < q) (hqQ : q ≤ Q)
    (hux : u ≤ A * exp (-x ^ 2 / q))
    (hvy : v ≤ A * exp (-y ^ 2 / q))
    (hpair : u * v ≤ A ^ 2 * exp (-d ^ 2 / q)) :
    u * v ≤ A ^ 2 * exp (-d ^ 2 / Q - (Q - q) / (q * Q) * (x ^ 2 + y ^ 2)) := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hsingle : u * v ≤ A ^ 2 * exp (-(x ^ 2 + y ^ 2) / q) := by
    calc
      _ ≤ (A * exp (-x ^ 2 / q)) * (A * exp (-y ^ 2 / q)) :=
        mul_le_mul hux hvy hv (hu.trans hux)
      _ = A ^ 2 * exp (-(x ^ 2 + y ^ 2) / q) := by
        rw [show -(x ^ 2 + y ^ 2) / q = -x ^ 2 / q + -y ^ 2 / q by ring,
          exp_add]
        ring
  have hh := le_mul_exp_interpolate (sq_nonneg A) (div_nonneg hq.le hQ.le)
    ((div_le_one hQ).mpr hqQ) hpair hsingle
  convert hh using 1
  congr 2
  field_simp
  ring

/-- A linear exponential perturbation is absorbed by increasing a positive
Gaussian width from `q` to `Q`, with an explicit sharp coefficient. -/
theorem exp_neg_sq_div_add_mul_le {q Q : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (L x : ℝ) :
    exp (-x ^ 2 / q + L * x) ≤
      exp (L ^ 2 * q * Q / (4 * (Q - q))) * exp (-x ^ 2 / Q) := by
  have hQ : 0 < Q := hq.trans hqQ
  have hgap : 0 < Q - q := sub_pos.mpr hqQ
  rw [← exp_add]
  apply exp_le_exp.mpr
  have hid :
      L ^ 2 * q * Q / (4 * (Q - q)) + -x ^ 2 / Q - (-x ^ 2 / q + L * x) =
        (L * q * Q - 2 * (Q - q) * x) ^ 2 / (4 * (Q - q) * q * Q) := by
    field_simp
    ring
  have hnonneg :
      0 ≤ L ^ 2 * q * Q / (4 * (Q - q)) + -x ^ 2 / Q - (-x ^ 2 / q + L * x) := by
    rw [hid]
    positivity
  linarith

end Real
