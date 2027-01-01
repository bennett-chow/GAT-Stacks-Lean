/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Finite-support weight sums for entropy comparisons

The continuous weights `w * (1 - w)` and `min 1 (4 * w)` control the original
full sum on either side of the closed threshold one half. These are the algebraic
inputs to the corrected comparisons in Bamler III, arXiv:2009.03243v2,
`Lem_lower_bound_WW`, `Cl_m_12` and the comparison following `eq_tdw0_small`.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Real

/-- For weights in `[0,1]`, a center at most one half controls the full sum
by the sum of `w * (1 - w)` and its deviation from that center. -/
theorem finsum_le_two_mul_mul_one_sub_add_abs
    {ι : Type*} {w : ι → ℝ} (hwc : Function.HasFiniteSupport w)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m ≤ 1 / 2) :
    (∑ᶠ i, w i) ≤ 2 * (∑ᶠ i, w i * (1 - w i)) + 2 * |(∑ᶠ i, w i) - m| := by
  classical
  let s := hwc.toFinset
  have hwfin : (∑ᶠ i, w i) = ∑ i ∈ s, w i := finsum_eq_sum w hwc
  have hvfin : (∑ᶠ i, w i * (1 - w i)) = ∑ i ∈ s, w i * (1 - w i) := by
    apply finsum_eq_finsetSum_of_support_subset
    intro i hi
    apply hwc.mem_toFinset.mpr
    intro hwi
    exact hi (by simp only [hwi, zero_mul])
  rw [hwfin, hvfin]
  let U := ∑ i ∈ s, w i
  let V := ∑ i ∈ s, w i * (1 - w i)
  have hU : 0 ≤ U := Finset.sum_nonneg (fun i _ => (hw i).1)
  have hV : 0 ≤ V :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).1 (sub_nonneg.mpr (hw i).2))
  have hsq : (∑ i ∈ s, w i ^ 2) ≤ U ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => (hw i).1)
  have hVeq : V = U - ∑ i ∈ s, w i ^ 2 := by
    simp only [V, U, mul_sub, mul_one, pow_two, Finset.sum_sub_distrib]
  have hlow : U - U ^ 2 ≤ V := by linarith
  change U ≤ 2 * V + 2 * |U - m|
  have habs := abs_nonneg (U - m)
  have habs' := le_abs_self (U - m)
  by_cases hhalf : U ≤ 1 / 2
  · nlinarith [mul_nonneg hU (sub_nonneg.mpr hhalf)]
  · by_cases hone : U ≤ 1
    · have hcross : 0 ≤ (2 * U - 1) * (1 - U) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hone)
      nlinarith
    · linarith

/-- For nonnegative weights, clipping at one after multiplication by four and
deviation from a center at least one half together dominate one. -/
theorem one_le_finsum_min_one_four_mul_add_abs
    {ι : Type*} {w : ι → ℝ} (hwc : Function.HasFiniteSupport w)
    (hw : ∀ i, 0 ≤ w i) {m : ℝ} (hm : (1 / 2 : ℝ) ≤ m) :
    1 ≤ (∑ᶠ i, min 1 (4 * w i)) + 4 * |(∑ᶠ i, w i) - m| := by
  classical
  let s := hwc.toFinset
  have hwfin : (∑ᶠ i, w i) = ∑ i ∈ s, w i := finsum_eq_sum w hwc
  have hcfin : (∑ᶠ i, min 1 (4 * w i)) = ∑ i ∈ s, min 1 (4 * w i) := by
    apply finsum_eq_finsetSum_of_support_subset
    intro i hi
    apply hwc.mem_toFinset.mpr
    intro hwi
    exact hi (by simp only [hwi, mul_zero, min_eq_right zero_le_one])
  rw [hwfin, hcfin]
  let U := ∑ i ∈ s, w i
  have hU : 0 ≤ U := Finset.sum_nonneg (fun i _ => hw i)
  have hc (i : ι) : 0 ≤ min 1 (4 * w i) :=
    le_min zero_le_one (mul_nonneg (by norm_num) (hw i))
  have habs := abs_nonneg (U - m)
  by_cases hex : ∃ i ∈ s, 1 ≤ 4 * w i
  · obtain ⟨i, hi, hwi⟩ := hex
    have hsingle := Finset.single_le_sum (fun j _ => hc j) hi
    rw [min_eq_left hwi] at hsingle
    change 1 ≤ (∑ i ∈ s, min 1 (4 * w i)) + 4 * |U - m|
    linarith
  · have heq : (∑ i ∈ s, min 1 (4 * w i)) = 4 * U := by
      dsimp only [U]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact min_eq_right (le_of_not_ge (fun h => hex ⟨i, hi, h⟩))
    rw [heq]
    change 1 ≤ 4 * U + 4 * |U - m|
    by_cases hquarter : (1 / 4 : ℝ) ≤ U
    · linarith
    · nlinarith [neg_le_abs (U - m)]

end Real
