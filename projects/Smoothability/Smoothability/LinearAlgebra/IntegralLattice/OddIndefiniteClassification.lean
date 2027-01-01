/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.OddIndefiniteClassification

/-! # Unit diagonalization of actual odd indefinite unimodular lattice pairings -/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Every odd indefinite unimodular lattice has an actual integral unit diagonalization. -/
theorem hasUnitDiagonalization_of_odd_indefinite (L : IntegralLattice V)
    (hU : L.IsUnimodular) (hI : L.IsIndefinite) (hE : ¬L.IsEven) :
    L.integralForm.HasUnitDiagonalization := by
  let := L.isPerfPair_integralForm hU
  obtain ⟨hp, hn⟩ := L.isIndefinite_iff_exists_integral_pos_and_neg.mp hI
  have hodd : ∃ x : L, Odd (L.integralForm x x) := by
    rw [L.isEven_iff_of_integralForm_equiv L.integralForm (LinearEquiv.refl ℤ L)
      (fun _ => rfl)] at hE
    push Not at hE
    obtain ⟨x, hx⟩ := hE
    exact ⟨x, Int.not_even_iff_odd.mp hx⟩
  exact L.integralForm.hasUnitDiagonalization_of_odd_indefinite L.isSymm_integralForm hodd hp hn

/-- The positive and negative unit lines exist simultaneously and orthogonally in
every odd indefinite unimodular lattice. -/
theorem exists_orthogonal_unit_pair_of_odd_indefinite (L : IntegralLattice V)
    (hU : L.IsUnimodular) (hI : L.IsIndefinite) (hE : ¬L.IsEven) :
    ∃ u v : L, L.integralForm u u = 1 ∧ L.integralForm v v = -1 ∧
      L.integralForm u v = 0 := by
  let := L.isPerfPair_integralForm hU
  obtain ⟨e, he, hee⟩ := L.exists_primitive_isotropic_of_indefinite hU hI
  have hodd : ∃ x : L, Odd (L.integralForm x x) := by
    rw [L.isEven_iff_of_integralForm_equiv L.integralForm (LinearEquiv.refl ℤ L)
      (fun _ => rfl)] at hE
    push Not at hE
    obtain ⟨x, hx⟩ := hE
    exact ⟨x, Int.not_even_iff_odd.mp hx⟩
  obtain ⟨u, v, hu, hv, huv, _⟩ :=
    L.isSymm_integralForm.exists_orthogonal_unit_pair_of_isotropic he hee hodd
  exact ⟨u, v, hu, hv, huv⟩

end TauCeti.IntegralLattice
