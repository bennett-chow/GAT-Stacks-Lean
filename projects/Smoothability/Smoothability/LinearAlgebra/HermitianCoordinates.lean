/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.HermitianVolumeBasis

/-! # Metric formulas in Hermitian orthonormal coordinates -/

public section
noncomputable section
open scoped ComplexConjugate

namespace Smoothability
variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]

/-- Coordinates in any Hermitian orthonormal basis recover the full original Hermitian form. -/
theorem hermitianBasis_inner (h : InnerProductSpace.Core ℂ V) (b : Module.Basis ι ℂ V)
    (hb : ∀ i j, h.inner (b i) (b j) = if i = j then 1 else 0) (v w : V) :
    ∑ i, conj (b.repr v i) * b.repr w i = h.inner v w := by
  let := h
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  have hb' : Orthonormal ℂ b := orthonormal_iff_ite.mpr hb
  have hh := (b.toOrthonormalBasis hb').sum_inner_mul_inner v w
  simp only [Module.Basis.coe_toOrthonormalBasis] at hh
  simp_rw [hermitianBasis_repr h b hb]
  convert hh using 1
  congr 1
  ext i
  rw [← inner_conj_symm (𝕜 := ℂ) v (b i)]

/-- The sum of the complex coordinate norm squares is the original Hermitian square. -/
theorem hermitianBasis_normSq (h : InnerProductSpace.Core ℂ V) (b : Module.Basis ι ℂ V)
    (hb : ∀ i j, h.inner (b i) (b j) = if i = j then 1 else 0) (v : V) :
    ∑ i, Complex.normSq (b.repr v i) = (h.inner v v).re := by
  have hh := congrArg Complex.reCLM (hermitianBasis_inner h b hb v v)
  simpa only [map_sum, Complex.reCLM_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply, neg_mul, sub_neg_eq_add] using hh

end Smoothability
