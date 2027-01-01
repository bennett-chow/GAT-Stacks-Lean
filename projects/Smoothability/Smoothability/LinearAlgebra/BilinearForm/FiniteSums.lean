/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.EvenCore
public import Mathlib.LinearAlgebra.Pi

/-! # Finite orthogonal sums and integral normal-form models -/

public section

namespace LinearMap.BilinForm

section General
variable {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- The finite orthogonal sum of a family of bilinear forms. -/
def pi (B : ∀ i, LinearMap.BilinForm R (M i)) : LinearMap.BilinForm R (∀ i, M i) :=
  ∑ i, (B i).comp (LinearMap.proj i) (LinearMap.proj i)

@[simp]
theorem pi_apply (B : ∀ i, LinearMap.BilinForm R (M i)) (x y : ∀ i, M i) :
    pi B x y = ∑ i, B i (x i) (y i) := by
  simp [pi]

/-- A finite orthogonal sum of symmetric forms is symmetric. -/
theorem pi_isSymm (B : ∀ i, LinearMap.BilinForm R (M i)) (hB : ∀ i, (B i).IsSymm) :
    (pi B).IsSymm := by
  constructor
  intro x y
  simp only [pi_apply]
  exact Finset.sum_congr rfl (fun i _ => (hB i).eq _ _)

end General

section Succ
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Splitting the first coordinate identifies a finite, possibly heterogeneous,
orthogonal sum with its first summand and the sum of its remaining summands. -/
def piHeadTailIsometry {n : ℕ} {F : Fin (n + 1) → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    (B : ∀ i, LinearMap.BilinForm R (F i)) :
    ((B 0).prod (pi (fun i : Fin n => B i.succ))).IsometryEquiv (pi B) where
  toLinearEquiv := Fin.consLinearEquiv R F
  map_app' x y := by
    simp [pi_apply, Fin.sum_univ_succ, prod_apply, Fin.consLinearEquiv]

/-- Splitting the first coordinate realizes a finite orthogonal sum as a product. -/
def piConsIsometry (B : LinearMap.BilinForm R M) (n : ℕ) :
    (B.prod (pi (fun _ : Fin n => B))).IsometryEquiv (pi (fun _ : Fin (n + 1) => B)) where
  toLinearEquiv := Fin.consLinearEquiv R (fun _ : Fin (n + 1) => M)
  map_app' x y := by
    simp [pi_apply, Fin.sum_univ_succ, prod_apply, Fin.consLinearEquiv]

/-- Swapping two orthogonal summands preserves their form. -/
def prodCommIsometry {N : Type*} [AddCommGroup N] [Module R N]
    (B : LinearMap.BilinForm R M) (C : LinearMap.BilinForm R N) :
    (B.prod C).IsometryEquiv (C.prod B) where
  toLinearEquiv := LinearEquiv.prodComm R M N
  map_app' x y := by simp [prod_apply, add_comm]

end Succ

/-- A rank-one integral form with coefficient `a`. -/
def integralLine (a : ℤ) : LinearMap.BilinForm ℤ ℤ := a • LinearMap.mul ℤ ℤ

@[simp]
theorem integralLine_apply (a x y : ℤ) : integralLine a x y = a * (x * y) := by rfl

/-- A diagonal integral form on its coordinate lattice. -/
def integralDiagonal {n : ℕ} (d : Fin n → ℤ) : LinearMap.BilinForm ℤ (Fin n → ℤ) :=
  pi (fun i => integralLine (d i))

@[simp]
theorem integralDiagonal_apply {n : ℕ} (d : Fin n → ℤ) (x y : Fin n → ℤ) :
    integralDiagonal d x y = ∑ i, d i * (x i * y i) := by simp [integralDiagonal]

/-- Prepending one diagonal entry is an integral orthogonal-sum isometry. -/
def integralDiagonalConsIsometry {n : ℕ} (a : ℤ) (d : Fin n → ℤ) :
    ((integralLine a).prod (integralDiagonal d)).IsometryEquiv
      (integralDiagonal (Fin.cons a d)) where
  toLinearEquiv := Fin.consLinearEquiv ℤ (fun _ : Fin (n + 1) => ℤ)
  map_app' x y := by
    simp [integralDiagonal_apply, Fin.sum_univ_succ, prod_apply, Fin.consLinearEquiv]

/-- The standard orthogonal sum of `n` integral hyperbolic planes. -/
@[expose] def integralHyperbolic (n : ℕ) : LinearMap.BilinForm ℤ (Fin n → ℤ × ℤ) :=
  pi (fun _ => Smoothability.EvenCore.hyperbolicPlane)

@[simp]
theorem integralHyperbolic_apply (n : ℕ) (x y : Fin n → ℤ × ℤ) :
    integralHyperbolic n x y = ∑ i, ((x i).1 * (y i).2 + (x i).2 * (y i).1) := by
  simp [integralHyperbolic]

/-- Every standard hyperbolic sum is even, including the zero-dimensional sum. -/
theorem integralHyperbolic_even (n : ℕ) (x : Fin n → ℤ × ℤ) :
    Even (integralHyperbolic n x x) := by
  have h : integralHyperbolic n x x = 2 * ∑ i, (x i).1 * (x i).2 := by
    rw [integralHyperbolic_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  exact even_two_mul _

/-- The rank of the hyperbolic sum is twice the number of planes. -/
theorem finrank_integralHyperbolic (n : ℕ) : Module.finrank ℤ (Fin n → ℤ × ℤ) = 2 * n := by
  simp [Module.finrank_pi_fintype, Module.finrank_prod, Nat.mul_comm]

end LinearMap.BilinForm
