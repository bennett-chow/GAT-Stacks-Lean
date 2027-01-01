/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The Gaussian sum at the two edges of a flying wing

The step h is the reciprocal of the Gaussian width. A sum over the
integer lattice is controlled uniformly in its center by telescoping
increments of arctangent. The radial computation concerns only the
profile after removing the axial exponential.
-/

open Real Set

namespace RicciFlow.Geometry.WingKernel

-- BEGIN READER comparison
theorem comparison {u v : ℝ} (h : |v - u| ≤ 1) :
    exp (-(u ^ 2)) ≤ 3 * (1 / (1 + v ^ 2)) := by
  have hv : (v - u) ^ 2 ≤ 1 := by
    simpa using (pow_le_pow_left₀ (abs_nonneg (v - u)) h 2)
  rw [exp_neg, inv_eq_one_div, ← mul_div_assoc]
  apply (div_le_div_iff₀ (exp_pos _) (by positivity)).mpr
  nlinarith [sq_nonneg (v - 2 * u), add_one_le_exp (u ^ 2)]
-- END READER comparison

-- BEGIN READER step
theorem step (u : ℝ) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    h * exp (-(u ^ 2)) ≤ 3 * (arctan (u + h) - arctan u) := by
  obtain ⟨v, hv, e⟩ := exists_hasDerivAt_eq_slope arctan
    (fun x => 1 / (1 + x ^ 2)) (lt_add_of_pos_right u hh)
    continuous_arctan.continuousOn (fun x _ => hasDerivAt_arctan x)
  have hstep : |v - u| ≤ 1 := (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have hv' := comparison hstep
  rw [show u + h - u = h by ring] at e
  rw [e, ← mul_div_assoc] at hv'
  simpa [mul_comm] using (le_div_iff₀ hh).mp hv'
-- END READER step

-- BEGIN READER half_line
theorem half_line (y : ℝ) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, h * exp (-((i * h - y) ^ 2)) ≤ 3 * π := by
  let f : ℕ → ℝ := fun i => arctan (i * h - y)
  calc
    _ ≤ ∑ i ∈ Finset.range N, 3 * (f (i + 1) - f i) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      unfold f
      rw [Nat.cast_add, Nat.cast_one, show ((i : ℝ) + 1) * h - y = i * h - y + h by ring]
      exact step _ hh h1
    _ = 3 * (f N - f 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ _ := by
      have hN : f N < π / 2 := arctan_lt_pi_div_two _
      have h0 : -(π / 2) < f 0 := neg_pi_div_two_lt_arctan _
      linarith only [hN, h0]
-- END READER half_line

-- BEGIN READER half_sum
theorem half_sum (y : ℝ) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    ∃ t ≤ 3 * π, HasSum (fun i : ℕ => h * exp (-((i * h - y) ^ 2))) t := by
  have hp : ∀ i : ℕ, 0 ≤ h * exp (-((i * h - y) ^ 2)) := by intro i; positivity
  exact ⟨_, Real.tsum_le_of_sum_range_le hp (half_line y hh h1),
    (summable_of_sum_range_le hp (half_line y hh h1)).hasSum⟩
-- END READER half_sum

-- BEGIN READER lattice
theorem lattice (y : ℝ) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    ∃ t ≤ 6 * π, HasSum (fun i : ℤ => h * exp (-((i * h - y) ^ 2))) t := by
  obtain ⟨a, ha, ha'⟩ := half_sum y hh h1
  obtain ⟨b, hb, hb'⟩ := half_sum (-h - y) hh h1
  refine ⟨a + b, by linarith, HasSum.of_nat_of_neg_add_one ?_ ?_⟩
  · simpa using ha'
  · convert hb' using 1
    funext n
    push_cast
    ring_nf
-- END READER lattice

-- BEGIN READER pair
theorem pair (y z : ℝ) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    ∃ t ≤ 12 * π, HasSum (fun i : ℤ =>
      h * (exp (-((i * h - y) ^ 2)) + exp (-((i * h - z) ^ 2)))) t := by
  obtain ⟨a, ha, ha'⟩ := lattice y hh h1
  obtain ⟨b, hb, hb'⟩ := lattice z hh h1
  exact ⟨a + b, by linarith, by simpa only [mul_add] using ha'.add hb'⟩
-- END READER pair

/-- The positive radial factor after removing the horizontal exponential. -/
noncomputable def weight (r : ℝ) : ℝ := exp (-r / 2) * r ^ (-(1 / 2 : ℝ))

/-- The corrected radial profile. -/
noncomputable def profile (r : ℝ) : ℝ := weight r * (1 - 1 / r)

/-- The formula for the first derivative, defined for all positive arguments. -/
noncomputable def slope (r : ℝ) : ℝ := weight r *
  ((-1 / 2 - 1 / (2 * r)) * (1 - 1 / r) + 1 / r ^ 2)

-- BEGIN READER weight_rate
theorem weight_rate {r : ℝ} (hr : 0 < r) :
    HasDerivAt weight (weight r * (-1 / 2 - 1 / (2 * r))) r := by
  have hi := hasDerivAt_id' r
  have hp := hi.rpow_const (p := -(1 / 2 : ℝ)) (.inl hr.ne')
  unfold weight
  convert ((hi.neg.div_const 2).exp.mul hp) using 1
  simp only [Pi.neg_apply]
  rw [Real.rpow_sub_one hr.ne']
  field_simp
  ring
-- END READER weight_rate

-- BEGIN READER profile_rate
theorem profile_rate {r : ℝ} (hr : 0 < r) : HasDerivAt profile (slope r) r := by
  have hh := ((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id' r) hr.ne').const_sub 1
  unfold profile slope
  convert (weight_rate hr).mul hh using 1
  simp only [Pi.div_apply]
  ring
-- END READER profile_rate

-- BEGIN READER radial
theorem radial {r : ℝ} (hr : 0 < r) :
    HasDerivAt slope
      (weight r * (-3 / (4 * r ^ 2) - 9 / (4 * r ^ 3)) - slope r / r + profile r / 4) r := by
  have hi := hasDerivAt_id' r
  have he := ((hasDerivAt_const r (1 : ℝ)).div (hi.const_mul 2) (by positivity)).const_sub (-1 / 2)
  have hf := ((hasDerivAt_const r (1 : ℝ)).div hi hr.ne').const_sub 1
  have hg := (hasDerivAt_const r (1 : ℝ)).div (hi.pow 2) (pow_ne_zero 2 hr.ne')
  unfold profile slope
  convert (weight_rate hr).mul ((he.mul hf).add hg) using 1
  simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  field_simp
  ring
-- END READER radial

-- BEGIN READER margin
theorem margin {r : ℝ} (hr : 1 < r) :
    0 < profile r ∧ deriv slope r + slope r / r - profile r / 4 ≤
      -(3 / (4 * r ^ 2)) * profile r := by
  have hp : 0 < r := by linarith
  have hw : 0 < weight r := by unfold weight; positivity
  have hh : 0 < 1 - 1 / r := sub_pos.mpr ((div_lt_one hp).mpr hr)
  rw [(radial hp).deriv]
  unfold profile
  refine ⟨by positivity, ?_⟩
  field_simp
  linarith
-- END READER margin

end RicciFlow.Geometry.WingKernel
