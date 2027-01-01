/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Group.Int.Even

/-! # Complex dimension of an actual quaternionic structure

An actual conjugate-linear endomorphism squaring to minus the identity forces
even complex dimension. The proof uses its matrix on an arbitrary finite basis:
`A * conj(A) = -I`. Taking determinants gives a nonnegative squared complex
modulus equal to `(-1)^dim`. No inner product or positive dimension is assumed.
Restriction to the literal kernel of an intertwining complex-linear operator
also gives even dimension, requiring finite-dimensionality only of the kernel.
The two-kernel consequence concerns the integer difference of their dimensions.
These are algebra statements, not an analytic index theorem.
-/

public section

open scoped BigOperators

namespace Smoothability

/-- A conjugate-linear map squaring to minus the identity makes the original
complex dimension even, including when the original vector space is zero. -/
theorem even_finrank_of_conjugateLinear_sq_neg_id
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (J : V →ₛₗ[starRingEnd ℂ] V) (hJ : ∀ v, J (J v) = -v) :
    Even (Module.finrank ℂ V) := by
  classical
  let b := Module.finBasis ℂ V
  let A : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    fun i j => b.coord i (J (b j))
  have hcoord (v : V) (i : Fin (Module.finrank ℂ V)) :
      b.coord i (J v) =
        ∑ k, (starRingEnd ℂ) (b.repr v k) * b.coord i (J (b k)) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smulₛₗ, smul_eq_mul, RingHom.id_apply]
  have hmul : A * (starRingEnd ℂ).mapMatrix A = -1 := by
    ext i j
    have hc := hcoord (J (b j)) i
    rw [hJ] at hc
    change (∑ k, b.coord i (J (b k)) *
      (starRingEnd ℂ) (b.coord k (J (b j)))) = -(if i = j then 1 else 0)
    simpa only [map_neg, Module.Basis.coord_apply,
      Module.Basis.repr_self_apply, mul_comm, eq_comm] using hc.symm
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, ← (starRingEnd ℂ).map_det A, Matrix.det_neg,
    Matrix.det_one, mul_one, Fintype.card_fin, Complex.mul_conj] at hd
  by_contra hn
  have hodd : Odd (Module.finrank ℂ V) := Nat.not_even_iff_odd.mp hn
  rw [hodd.neg_one_pow] at hd
  have hr : Complex.normSq A.det = -1 := by
    simpa only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] using
      congrArg Complex.re hd
  linarith [Complex.normSq_nonneg A.det]


section Kernel

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (D : V →ₗ[ℂ] W) (JV : V →ₛₗ[starRingEnd ℂ] V)
  (JW : W →ₛₗ[starRingEnd ℂ] W)
  (hcomm : ∀ v, D (JV v) = JW (D v))

include JW hcomm

/-- Only finite-dimensionality of the literal kernel is needed. The target
conjugate-linear map need not independently square to minus the identity. -/
theorem even_finrank_ker_of_conjugateLinear_intertwining
    [FiniteDimensional ℂ D.ker] (hJV : ∀ v, JV (JV v) = -v) :
    Even (Module.finrank ℂ D.ker) := by
  let J : D.ker →ₛₗ[starRingEnd ℂ] D.ker := JV.restrict fun v hv => by
    apply LinearMap.mem_ker.mpr
    rw [hcomm, LinearMap.mem_ker.mp hv, map_zero]
  apply even_finrank_of_conjugateLinear_sq_neg_id J
  intro v
  apply Subtype.ext
  change JV (JV (v : V)) = -(v : V)
  exact hJV v

end Kernel

/-- Two actual complex-linear operators with the two intertwining equations
have an even integer difference of complex kernel dimensions. The two ambient
spaces need not be finite-dimensional, and no relation of adjointness is used. -/
theorem even_sub_finrank_ker_of_conjugateLinear_intertwining
    {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (Dplus : V →ₗ[ℂ] W) (Dminus : W →ₗ[ℂ] V)
    [FiniteDimensional ℂ Dplus.ker] [FiniteDimensional ℂ Dminus.ker]
    (JV : V →ₛₗ[starRingEnd ℂ] V) (JW : W →ₛₗ[starRingEnd ℂ] W)
    (hJV : ∀ v, JV (JV v) = -v) (hJW : ∀ w, JW (JW w) = -w)
    (hplus : ∀ v, Dplus (JV v) = JW (Dplus v))
    (hminus : ∀ w, Dminus (JW w) = JV (Dminus w)) :
    Even ((Module.finrank ℂ Dplus.ker : ℤ) -
      (Module.finrank ℂ Dminus.ker : ℤ)) := by
  have hp : Even (Module.finrank ℂ Dplus.ker : ℤ) :=
    (Int.even_coe_nat _).mpr
      (even_finrank_ker_of_conjugateLinear_intertwining Dplus JV JW hplus hJV)
  have hm : Even (Module.finrank ℂ Dminus.ker : ℤ) :=
    (Int.even_coe_nat _).mpr
      (even_finrank_ker_of_conjugateLinear_intertwining Dminus JW JV hminus hJW)
  exact hp.sub hm

end Smoothability
