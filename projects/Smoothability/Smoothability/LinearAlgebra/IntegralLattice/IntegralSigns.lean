/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Signature
public import TauCeti.Algebra.Module.Lattice

/-! # Detecting lattice indefiniteness on integral vectors -/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Positive rational self-pairings occur on integral lattice vectors as well. -/
theorem exists_integralForm_pos_iff (L : IntegralLattice V) :
    (∃ x : L, 0 < L.integralForm x x) ↔ ∃ x : V, 0 < L.form x x := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [← L.integralForm_cast]
    exact_mod_cast hx
  · rintro ⟨v, hv⟩
    obtain ⟨s, hs, hsv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier v
    let x : L := ⟨s • v, hsv⟩
    have hx : 0 < (L.integralForm x x : ℚ) := by
      rw [L.integralForm_cast]
      change 0 < L.form (s • v) (s • v)
      simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
      have hs' : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs
      nlinarith [sq_pos_of_ne_zero hs']
    exact ⟨x, by exact_mod_cast hx⟩

/-- Negative rational self-pairings occur on integral lattice vectors as well. -/
theorem exists_integralForm_neg_iff (L : IntegralLattice V) :
    (∃ x : L, L.integralForm x x < 0) ↔ ∃ x : V, L.form x x < 0 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [← L.integralForm_cast]
    exact_mod_cast hx
  · rintro ⟨v, hv⟩
    obtain ⟨s, hs, hsv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier v
    let x : L := ⟨s • v, hsv⟩
    have hx : (L.integralForm x x : ℚ) < 0 := by
      rw [L.integralForm_cast]
      change L.form (s • v) (s • v) < 0
      simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
      have hs' : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs
      nlinarith [sq_pos_of_ne_zero hs']
    exact ⟨x, by exact_mod_cast hx⟩

/-- Indefiniteness is equivalent to representing both signs on the actual integral carrier. -/
theorem isIndefinite_iff_exists_integral_pos_and_neg (L : IntegralLattice V) :
    L.IsIndefinite ↔ (∃ x : L, 0 < L.integralForm x x) ∧
      (∃ x : L, L.integralForm x x < 0) := by
  rw [L.isIndefinite_iff_exists_pos_and_exists_neg,
    L.exists_integralForm_pos_iff, L.exists_integralForm_neg_iff]

end TauCeti.IntegralLattice
