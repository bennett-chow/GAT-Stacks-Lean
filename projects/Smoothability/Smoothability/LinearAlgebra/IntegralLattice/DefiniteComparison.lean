/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.IntegralSigns
public import Smoothability.LinearAlgebra.IntegralLattice.Inertia
public import IndexTheory.Donaldson.IntegralForm

/-! # Agreement of the integral Donaldson and rational inertia definite predicates -/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Strict positivity can be checked on the actual integral carrier. -/
theorem isPosDef_iff_integral_positiveDefinite (L : IntegralLattice V) :
    L.IsPosDef ↔ IndexTheory.Donaldson.PositiveDefinite L.integralForm := by
  rw [L.isPosDef_iff]
  constructor
  · intro h x hx
    have hx' : (x : V) ≠ 0 := by simpa using hx
    have hp := h x hx'
    rw [← L.integralForm_cast] at hp
    exact_mod_cast hp
  · intro h v hv
    obtain ⟨s, hs, hsv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier v
    let x : L := ⟨s • v, hsv⟩
    have hx : x ≠ 0 := by
      intro hz
      have hz' : s • v = 0 := congrArg Subtype.val hz
      have hz'' : (s : ℚ) • v = 0 := by
        simpa only [Int.cast_smul_eq_zsmul] using hz'
      exact smul_ne_zero (Int.cast_ne_zero.mpr hs) hv hz''
    have hp : 0 < (L.integralForm x x : ℚ) := by exact_mod_cast h x hx
    rw [L.integralForm_cast] at hp
    change 0 < L.form (s • v) (s • v) at hp
    simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul] at hp
    nlinarith [sq_nonneg (s : ℚ)]

/-- Strict negativity uses the same sign convention in the two APIs. -/
theorem isNegDef_iff_integral_negativeDefinite (L : IntegralLattice V) :
    L.IsNegDef ↔ IndexTheory.Donaldson.PositiveDefinite (-L.integralForm) := by
  rw [L.isNegDef_iff]
  constructor
  · intro h x hx
    have hx' : (x : V) ≠ 0 := by simpa using hx
    have hp := h x hx'
    rw [← L.integralForm_cast] at hp
    have hn : L.integralForm x x < 0 := by exact_mod_cast hp
    simpa only [LinearMap.neg_apply, neg_pos] using hn
  · intro h v hv
    obtain ⟨s, hs, hsv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier v
    let x : L := ⟨s • v, hsv⟩
    have hx : x ≠ 0 := by
      intro hz
      have hz' : s • v = 0 := congrArg Subtype.val hz
      have hz'' : (s : ℚ) • v = 0 := by
        simpa only [Int.cast_smul_eq_zsmul] using hz'
      exact smul_ne_zero (Int.cast_ne_zero.mpr hs) hv hz''
    have hn : L.integralForm x x < 0 := by
      simpa only [LinearMap.neg_apply, neg_pos] using h x hx
    have hp : (L.integralForm x x : ℚ) < 0 := by exact_mod_cast hn
    rw [L.integralForm_cast] at hp
    change L.form (s • v) (s • v) < 0 at hp
    simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul] at hp
    nlinarith [sq_nonneg (s : ℚ)]

/-- Donaldson's integral definite predicate agrees with the inertia-based signs. -/
theorem integral_isDefinite_iff (L : IntegralLattice V) :
    IndexTheory.Donaldson.IsDefinite L.integralForm ↔ L.IsPosDef ∨ L.IsNegDef := by
  rw [IndexTheory.Donaldson.IsDefinite, L.isPosDef_iff_integral_positiveDefinite,
    L.isNegDef_iff_integral_negativeDefinite]

/-- For a nondegenerate lattice, failure of definiteness is precisely indefiniteness.
Rank zero is definite under the producer's convention, so is handled correctly. -/
theorem not_integral_isDefinite_iff_isIndefinite (L : IntegralLattice V)
    [L.IsNondegenerate] :
    ¬IndexTheory.Donaldson.IsDefinite L.integralForm ↔ L.IsIndefinite := by
  rw [L.integral_isDefinite_iff, L.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero,
    L.isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero, L.sigNull_eq_zero_of_nondegenerate]
  rw [L.isIndefinite_iff_not_semidef, L.isPosSemidef_iff_sigNeg_eq_zero,
    L.isNegSemidef_iff_sigPos_eq_zero]
  tauto

end TauCeti.IntegralLattice
