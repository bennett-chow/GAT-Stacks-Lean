/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.FiniteSums
public import Smoothability.LinearAlgebra.BilinearForm.IsometryProperties

/-! # Nondegeneracy of finite orthogonal sums -/

public section

namespace LinearMap.BilinForm

variable {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Pairing with one supported left coordinate reads exactly that component. -/
theorem pi_single_left [DecidableEq ι] (B : ∀ i, LinearMap.BilinForm R (M i))
    (i : ι) (x : M i) (y : ∀ i, M i) :
    pi B (Pi.single i x) y = B i x (y i) := by
  rw [pi_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, map_zero, LinearMap.zero_apply]
  · simp

/-- Pairing with one supported right coordinate reads exactly that component. -/
theorem pi_single_right [DecidableEq ι] (B : ∀ i, LinearMap.BilinForm R (M i))
    (i : ι) (x : ∀ i, M i) (y : M i) :
    pi B x (Pi.single i y) = B i (x i) y := by
  rw [pi_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, map_zero]
  · simp

/-- A finite orthogonal sum is nondegenerate precisely when each summand is. -/
theorem nondegenerate_pi_iff (B : ∀ i, LinearMap.BilinForm R (M i)) :
    (pi B).Nondegenerate ↔ ∀ i, (B i).Nondegenerate := by
  classical
  constructor
  · intro h i
    constructor
    · intro x hx
      have hz := h.1 (Pi.single i x) fun y => by rw [pi_single_left, hx]
      simpa using congrFun hz i
    · intro y hy
      have hz := h.2 (Pi.single i y) fun x => by rw [pi_single_right, hy]
      simpa using congrFun hz i
  · intro h
    constructor
    · intro x hx
      funext i
      apply (h i).1
      intro y
      simpa only [pi_single_right] using hx (Pi.single i y)
    · intro y hy
      funext i
      apply (h i).2
      intro x
      simpa only [pi_single_left] using hy (Pi.single i x)

end LinearMap.BilinForm
