/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.IntegralNormalForms
public import Mathlib.Data.Fintype.EquivFin

/-! # Integral permutation isometries between unit diagonals -/

public section

namespace LinearMap.BilinForm

/-- Permuting matching diagonal entries is an integral isometry. -/
def integralDiagonalReindexIsometry {n m : ℕ} (d : Fin n → ℤ) (d' : Fin m → ℤ)
    (e : Fin n ≃ Fin m) (he : ∀ i, d' (e i) = d i) :
    (integralDiagonal d).IsometryEquiv (integralDiagonal d') where
  toLinearEquiv := LinearEquiv.piCongrLeft' ℤ (fun _ : Fin n => ℤ) e
  map_app' x y := by
    rw [integralDiagonal_apply, integralDiagonal_apply]
    change (∑ j : Fin m, d' j * (x (e.symm j) * y (e.symm j))) =
      ∑ i : Fin n, d i * (x i * y i)
    rw [← e.sum_comp (fun j => d' j * (x (e.symm j) * y (e.symm j)))]
    simp only [e.symm_apply_apply, he]

/-- Unit-valued diagonals with the same two sign counts have an entry-preserving
bijection of their coordinate sets, including empty coordinate sets. -/
theorem exists_equiv_unit_diagonals_of_sign_counts {n m : ℕ}
    (d : Fin n → ℤ) (d' : Fin m → ℤ) (hd : ∀ i, IsUnit (d i))
    (hd' : ∀ j, IsUnit (d' j))
    (hp : (Finset.univ.filter fun i => 0 < d i).card =
      (Finset.univ.filter fun j => 0 < d' j).card)
    (hn : (Finset.univ.filter fun i => d i < 0).card =
      (Finset.univ.filter fun j => d' j < 0).card) :
    ∃ e : Fin n ≃ Fin m, ∀ i, d' (e i) = d i := by
  classical
  have hpos (i : Fin n) : d i = 1 ↔ 0 < d i := by
    rcases Int.isUnit_iff.mp (hd i) with h | h <;> simp [h]
  have hpos' (j : Fin m) : d' j = 1 ↔ 0 < d' j := by
    rcases Int.isUnit_iff.mp (hd' j) with h | h <;> simp [h]
  have hneg (i : Fin n) : d i = -1 ↔ d i < 0 := by
    rcases Int.isUnit_iff.mp (hd i) with h | h <;> simp [h]
  have hneg' (j : Fin m) : d' j = -1 ↔ d' j < 0 := by
    rcases Int.isUnit_iff.mp (hd' j) with h | h <;> simp [h]
  have hc (z : ℤ) : Fintype.card {i : Fin n // d i = z} =
      Fintype.card {j : Fin m // d' j = z} := by
    by_cases hz1 : z = 1
    · subst z
      simpa only [Fintype.card_subtype, hpos, hpos'] using hp
    by_cases hzm1 : z = -1
    · subst z
      simpa only [Fintype.card_subtype, hneg, hneg'] using hn
    have hi (i : Fin n) : d i ≠ z := by
      rcases Int.isUnit_iff.mp (hd i) with h | h <;> omega
    have hj (j : Fin m) : d' j ≠ z := by
      rcases Int.isUnit_iff.mp (hd' j) with h | h <;> omega
    simp [hi, hj]
  let ef : ∀ z : ℤ, {i : Fin n // d i = z} ≃ {j : Fin m // d' j = z} :=
    fun z => Fintype.equivOfCardEq (hc z)
  exact ⟨Equiv.ofFiberEquiv ef, Equiv.ofFiberEquiv_map ef⟩

/-- Equal sign counts classify integral unit diagonals by actual integral isometry. -/
noncomputable def unitDiagonalIsometryOfSignCounts {n m : ℕ}
    (d : Fin n → ℤ) (d' : Fin m → ℤ) (hd : ∀ i, IsUnit (d i))
    (hd' : ∀ j, IsUnit (d' j))
    (hp : (Finset.univ.filter fun i => 0 < d i).card =
      (Finset.univ.filter fun j => 0 < d' j).card)
    (hn : (Finset.univ.filter fun i => d i < 0).card =
      (Finset.univ.filter fun j => d' j < 0).card) :
    (integralDiagonal d).IsometryEquiv (integralDiagonal d') :=
  let h := exists_equiv_unit_diagonals_of_sign_counts d d' hd hd' hp hn
  integralDiagonalReindexIsometry d d' h.choose h.choose_spec

end LinearMap.BilinForm
