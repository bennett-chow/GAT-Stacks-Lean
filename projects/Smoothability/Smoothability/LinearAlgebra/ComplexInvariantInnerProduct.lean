/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Tactic

/-! # Hermitian forms from complex-invariant real metrics

The construction uses the original complex module. It returns inner-product data only;
it does not install a new norm or topology on a fibre.
-/

public section
noncomputable section

namespace Smoothability

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]

omit [IsScalarTower ℝ ℂ V] in
/-- Invariance under multiplication by `i` makes it skew-adjoint. -/
theorem complexInvariantBilinForm_skew (b : LinearMap.BilinForm ℝ V)
    (hi : ∀ v w, b (Complex.I • v) (Complex.I • w) = b v w) (v w : V) :
    b (Complex.I • v) w = -b v (Complex.I • w) := by
  have h := hi v (Complex.I • w)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h
  linarith

private theorem bilinForm_complex_smul (b : LinearMap.BilinForm ℝ V) (z : ℂ) (v w : V) :
    b (z • v) w = z.re * b v w + z.im * b (Complex.I • v) w := by
  rw [← Complex.re_smul_add_im_smul z v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

/-- A positive symmetric real form invariant under the original complex unit gives a Hermitian
inner product on that original complex module. No norm or topology instance is changed. -/
@[expose, instance_reducible] def complexInvariantInnerProductCore (b : LinearMap.BilinForm ℝ V)
    (hs : b.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < b v v)
    (hi : ∀ v w, b (Complex.I • v) (Complex.I • w) = b v w) :
    InnerProductSpace.Core ℂ V where
  inner v w := (b v w : ℂ) + Complex.I * (b (Complex.I • v) w : ℂ)
  conj_inner_symm v w := by
    have h := complexInvariantBilinForm_skew b hi w v
    rw [hs.eq w (Complex.I • v)] at h
    apply Complex.ext
    · simpa using hs.eq w v
    · simp
      linarith
  re_inner_nonneg v := by
    change 0 ≤ ((b v v : ℂ) + Complex.I * (b (Complex.I • v) v : ℂ)).re
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    by_cases hv : v = 0
    · simp [hv]
    · exact (hp v hv).le
  add_left v w z := by
    simp only [map_add, smul_add, LinearMap.add_apply]
    push_cast
    ring
  smul_left v w z := by
    rw [← mul_smul, bilinForm_complex_smul b z v w,
      bilinForm_complex_smul b (Complex.I * z) v w]
    apply Complex.ext <;> simp
    ring
  definite v hv := by
    have h := congrArg Complex.re hv
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
      Complex.zero_re] at h
    by_contra hn
    exact (ne_of_gt (hp v hn)) h

/-- The Hermitian form has the original metric as real part. -/
theorem complexInvariantInnerProductCore_re (b : LinearMap.BilinForm ℝ V)
    (hs : b.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < b v v)
    (hi : ∀ v w, b (Complex.I • v) (Complex.I • w) = b v w) (v w : V) :
    ((complexInvariantInnerProductCore b hs hp hi).inner v w).re = b v w := by
  change ((b v w : ℂ) + Complex.I * (b (Complex.I • v) w : ℂ)).re = b v w
  simp

/-- The original complex action and metric determine the whole Hermitian form. -/
theorem complexInvariantInnerProductCore_apply (b : LinearMap.BilinForm ℝ V)
    (hs : b.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < b v v)
    (hi : ∀ v w, b (Complex.I • v) (Complex.I • w) = b v w) (v w : V) :
    (complexInvariantInnerProductCore b hs hp hi).inner v w =
      (b v w : ℂ) + Complex.I * (b (Complex.I • v) w : ℂ) := rfl

end Smoothability
