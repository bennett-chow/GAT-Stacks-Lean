/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A quantitative tangent inequality for real powers

On the nonnegative half-line, the Bregman divergence of a real power with
exponent at least two dominates the same power of the displacement.
Both zero arguments and the equality exponent two are included.
-/

set_option autoImplicit false
open Set
namespace Real

/-- For nonnegative arguments, the power Bregman divergence dominates the power of
their distance. The exponent may be any real number at least two. -/
theorem abs_sub_rpow_le_bregman {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 2 ≤ p) :
    |x - y| ^ p ≤ x ^ p - y ^ p - p * y ^ (p - 1) * (x - y) := by
  have hp1 : 1 ≤ p := by linarith
  have hpm : 1 ≤ p - 1 := by linarith
  by_cases hxy : y ≤ x
  · let f : ℝ → ℝ := fun r => r ^ p - y ^ p - p * y ^ (p - 1) * (r - y) -
      (r - y) ^ p
    have hd (r : ℝ) : HasDerivAt f
        (p * r ^ (p - 1) - p * y ^ (p - 1) - p * (r - y) ^ (p - 1)) r := by
      simpa only [f, id_eq, mul_one, one_mul] using!
        (((hasDerivAt_rpow_const (x := r) (Or.inr hp1)).sub_const (y ^ p)).sub
        (((hasDerivAt_id r).sub_const y).const_mul (p * y ^ (p - 1)))).sub
        (((hasDerivAt_id r).sub_const y).rpow_const (Or.inr hp1))
    have hm : MonotoneOn f (Ici y) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici y)
        (fun r _ => (hd r).continuousAt.continuousWithinAt)
        (fun r _ => (hd r).hasDerivWithinAt)
      intro r hr
      have hyr : y ≤ r := (interior_subset hr)
      have h := add_rpow_le_rpow_add hy (sub_nonneg.mpr hyr) hpm
      rw [add_sub_cancel] at h
      nlinarith
    have h := hm (by simp) hxy hxy
    simp only [f, sub_self, zero_rpow (by linarith : p ≠ 0), mul_zero] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith
  · have hxy' : x ≤ y := le_of_not_ge hxy
    let f : ℝ → ℝ := fun r => r ^ p - y ^ p - p * y ^ (p - 1) * (r - y) -
      (y - r) ^ p
    have hd (r : ℝ) : HasDerivAt f
        (p * r ^ (p - 1) - p * y ^ (p - 1) + p * (y - r) ^ (p - 1)) r := by
      simpa only [f, id_eq, mul_one, one_mul, neg_one_mul, neg_mul, sub_neg_eq_add] using!
        (((hasDerivAt_rpow_const (x := r) (Or.inr hp1)).sub_const (y ^ p)).sub
        (((hasDerivAt_id r).sub_const y).const_mul (p * y ^ (p - 1)))).sub
        (((hasDerivAt_id r).const_sub y).rpow_const (Or.inr hp1))
    have hm : AntitoneOn f (Icc 0 y) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 y)
        (fun r _ => (hd r).continuousAt.continuousWithinAt)
        (fun r _ => (hd r).hasDerivWithinAt)
      intro r hr
      have hr' : r ∈ Icc 0 y := interior_subset hr
      have h := add_rpow_le_rpow_add hr'.1 (sub_nonneg.mpr hr'.2) hpm
      rw [add_sub_cancel] at h
      nlinarith
    have h := hm ⟨hx, hxy'⟩ ⟨hy, le_rfl⟩ hxy'
    simp only [f, sub_self, zero_rpow (by linarith : p ≠ 0), mul_zero] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hxy'), neg_sub]
    linarith
/-- The power excess above its tangent at one controls the centered power. -/
theorem abs_sub_one_rpow_le {x p : ℝ} (hx : 0 ≤ x) (hp : 2 ≤ p) :
    |x - 1| ^ p ≤ x ^ p - 1 - p * (x - 1) := by
  simpa only [one_rpow, mul_one] using abs_sub_rpow_le_bregman hx zero_le_one hp
end Real
