/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weight in the angular variation of the radial heat coefficient

For a fixed lower limit u, the geometric application uses I(x) equal to the
integral of the inverse squared Jacobi length from u to x. We isolate the
calculus after that integral and its two derivative bounds have been supplied.
-/

namespace RicciFlow.RadialWeight

open Filter Topology

/-- The part of the weight depending on the upper limit. -/
noncomputable def weight (I : ℝ → ℝ) (x : ℝ) : ℝ := I x ^ 2 / x

/-- Compute the second derivative using only local data at a positive radius. -/
theorem second_derivative {I : ℝ → ℝ} {r p q : ℝ} (hr : 0 < r)
    (hs : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ I x)
    (hp : HasDerivAt I p r) (hq : HasDerivAt (deriv I) q r) :
    HasDerivAt (deriv (weight I))
      (2 / r * ((p - I r / r) ^ 2 + I r * q)) r := by
  have he : (fun x => 2 * (I x / x) * deriv I x - (I x / x) ^ 2)
      =ᶠ[𝓝 r] deriv (weight I) := by
    filter_upwards [hs, lt_mem_nhds hr] with x hx hxpos
    have h : x ≠ 0 := ne_of_gt hxpos
    have e := ((hx.hasDerivAt.pow 2).div (hasDerivAt_id' x) h).deriv
    unfold weight
    refine Eq.trans ?_ e.symm
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    field_simp
  have h := hp.div (hasDerivAt_id' r) hr.ne'
  have hd := HasDerivAt.sub ((h.const_mul 2).mul hq) (h.pow 2)
  refine (he.hasDerivAt_iff.mp hd).congr_deriv ?_
  simp only [hp.deriv, Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp
  ring

/-- The weight bends strictly upward near the observation point. -/
theorem positive_bending {I : ℝ → ℝ} {r p q : ℝ} (hr : 0 < r)
    (hs : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ I x)
    (hp : HasDerivAt I p r) (hq : HasDerivAt (deriv I) q r)
    (hpos : 0 < p) (hi : 0 ≤ I r)
    (hsmall : 8 * I r ≤ r * p) (hcurv : -(2 * p) ≤ r * q) :
    0 < deriv (deriv (weight I)) r := by
  rw [(second_derivative hr hs hp hq).deriv]
  refine mul_pos (div_pos (by norm_num) hr) ?_
  have h₁ : 8 * (I r / r) ≤ p := by
    rw [← mul_div_assoc, div_le_iff₀ hr, mul_comm p]
    exact hsmall
  have h₂ : -(2 * p / r) ≤ q := by
    rw [← neg_div, div_le_iff₀ hr, mul_comm q]
    exact hcurv
  have h₃ : -2 * p * (I r / r) ≤ I r * q := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₂ hi)
    ring
  nlinarith [mul_le_mul_of_nonneg_left h₁ hpos.le, sq_nonneg (I r / r), sq_pos_of_pos hpos]

end RicciFlow.RadialWeight
