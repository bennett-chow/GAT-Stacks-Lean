/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.NumberTheory.QuadraticForm.Meyer
public import Smoothability.LinearAlgebra.IntegralLattice.SmallRankClassification

/-! # Primitive isotropy of indefinite unimodular integral lattices in every rank -/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Meyer's rational isotropic vector can be cleared into the actual integral
carrier of any nondegenerate indefinite lattice in rank at least five. -/
theorem exists_ne_zero_integral_isotropic_of_five_le (L : IntegralLattice V)
    [L.IsNondegenerate] (hI : L.IsIndefinite) (h5 : 5 ≤ Module.finrank ℤ L) :
    ∃ x : L, x ≠ 0 ∧ L.integralForm x x = 0 := by
  let := L.finiteDimensional
  obtain ⟨hp, hn⟩ := L.isIndefinite_iff_exists_pos_and_exists_neg.mp hI
  obtain ⟨v, hv, hvv⟩ := L.norm.exists_ne_zero_isotropic_of_five_le_of_indefinite
    L.nondegenerate_norm (by rwa [← L.finrank_carrier])
    (by simpa only [L.norm_apply] using hp) (by simpa only [L.norm_apply] using hn)
  obtain ⟨s, hs, hsv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier v
  let x : L := ⟨s • v, hsv⟩
  have hx : (x : V) = (s : ℚ) • v := (Int.cast_smul_eq_zsmul ℚ s v).symm
  refine ⟨x, ?_, ?_⟩
  · intro h
    have hz : (s : ℚ) • v = 0 := by rw [← hx, h]; rfl
    exact hv ((smul_eq_zero.mp hz).resolve_left (Int.cast_ne_zero.mpr hs))
  · apply Int.cast_injective (α := ℚ)
    rw [L.integralForm_cast, Int.cast_zero, ← L.norm_apply, hx, QuadraticMap.map_smul, hvv,
      smul_zero]

/-- Every indefinite unimodular integral lattice has a primitive isotropic vector,
with no parity restriction and no lower-rank exclusion. -/
theorem exists_primitive_isotropic_of_indefinite (L : IntegralLattice V)
    (hU : L.IsUnimodular) (hI : L.IsIndefinite) :
    ∃ e : L, TauCeti.IsPrimitive e ∧ L.integralForm e e = 0 := by
  by_cases h4 : Module.finrank ℤ L ≤ 4
  · exact L.exists_primitive_isotropic_of_rank_le_four hU hI h4
  let : L.IsNondegenerate := ⟨hU.nondegenerate⟩
  obtain ⟨x, hx, hxx⟩ := L.exists_ne_zero_integral_isotropic_of_five_le hI (by omega)
  obtain ⟨_, e, _, he, _, hee⟩ := L.integralForm.exists_primitive_isotropic_factor hx hxx
  exact ⟨e, he, hee⟩

end TauCeti.IntegralLattice
