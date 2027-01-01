/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.BilinearForm.FullFrame

/-! # A global full-frame bound with a Gram-error term

A pointwise alternative to the good/bad-frame split in Bamler III after
`eq_int_chi_X_small`, using the existing totalized real square root.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LinearMap.BilinForm

/-- Every full finite family gives a square-root bound with its actual total
Gram error, including nonsymmetric forms and nonpositive quadratic values. -/
theorem sqrt_apply_self_le_sum_abs_add_gram_error
    {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ V) (v : ι → V)
    (hdim : Fintype.card ι = Module.finrank ℝ V) (w : V) :
    Real.sqrt (B w w) ≤ Real.sqrt 2 * (∑ i, |B w (v i)|) +
      Real.sqrt (2 * ∑ i, ∑ j, |B (v i) (v j) - (if i = j then 1 else 0)|) *
        Real.sqrt (B w w) := by
  let e := ∑ i, ∑ j, |B (v i) (v j) - (if i = j then 1 else 0)|
  have hA : 0 ≤ ∑ i, |B w (v i)| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  by_cases he : e ≤ 1 / 2
  · have hb := B.apply_self_le_two_mul_sum_sq_of_gram_error_le_half v hdim he w
    have hs := Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (fun i _ => abs_nonneg (B w (v i)))
    simp only [sq_abs] at hs
    have hh := Real.sqrt_le_sqrt
      (hb.trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)))
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hA] at hh
    exact hh.trans (le_add_of_nonneg_right
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  · have hlarge : (1 : ℝ) ≤ Real.sqrt (2 * e) := by
      have hh : 1 ≤ 2 * e := by linarith only [lt_of_not_ge he]
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hh
    calc
      Real.sqrt (B w w) = 1 * Real.sqrt (B w w) := by ring
      _ ≤ Real.sqrt (2 * e) * Real.sqrt (B w w) :=
        mul_le_mul_of_nonneg_right hlarge (Real.sqrt_nonneg _)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) hA)

end LinearMap.BilinForm
