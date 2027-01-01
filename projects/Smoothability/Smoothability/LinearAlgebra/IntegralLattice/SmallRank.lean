/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.RealMajorant
public import Smoothability.LinearAlgebra.ZLattice.SmallRank
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

/-!
# Short vectors in small-rank unimodular integral forms

The statement applies equally to positive definite, negative definite, and
indefinite forms. A real majorant supplies a genuine covolume-one Euclidean
lattice; the geometry-of-numbers theorem is applied to that majorant.
-/

public section

open Module MeasureTheory

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A unimodular integral form of rank one through four represents an integer of
absolute value less than two on a nonzero vector, without a definiteness premise. -/
theorem exists_ne_zero_abs_integralForm_lt_two (L : IntegralLattice V)
    (hU : L.IsUnimodular) (hd : 0 < finrank ℤ L) (h4 : finrank ℤ L ≤ 4) :
    ∃ x : L, x ≠ 0 ∧ |L.integralForm x x| < 2 := by
  let : L.IsNondegenerate := ⟨hU.nondegenerate⟩
  obtain ⟨φ, hφinj, hdiscrete, hspan, hbound, hcov⟩ := L.exists_real_majorant
  let : DiscreteTopology (LinearMap.range φ) := hdiscrete
  let : IsZLattice ℝ (LinearMap.range φ) := ⟨by rw [LinearMap.coe_range, hspan]⟩
  have hdisc : L.discriminant = 1 := (L.isUnimodular_iff_discriminant_eq_one).mp hU
  rw [hdisc, Nat.cast_one] at hcov
  have hcov1 : ZLattice.covolume (LinearMap.range φ) = 1 := by
    have hp := ZLattice.covolume_pos (LinearMap.range φ) volume
    nlinarith
  obtain ⟨y, hy, hyn⟩ := ZLattice.exists_ne_zero_sq_norm_lt_two (LinearMap.range φ)
    (by simpa using hd) (by simpa using h4) hcov1
  obtain ⟨x, hx⟩ := y.property
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    apply hy
    apply Subtype.ext
    simpa only [hx0, map_zero, ZeroMemClass.coe_zero] using hx.symm
  · have hlt : |(L.integralForm x x : ℝ)| < 2 :=
      (hbound x).trans_lt (by simpa only [hx] using hyn)
    exact_mod_cast hlt

/-- The small-rank alternative: isotropic, norm one, or norm minus one. -/
theorem exists_ne_zero_integralForm_zero_or_unit (L : IntegralLattice V)
    (hU : L.IsUnimodular) (hd : 0 < finrank ℤ L) (h4 : finrank ℤ L ≤ 4) :
    ∃ x : L, x ≠ 0 ∧ (L.integralForm x x = 0 ∨
      L.integralForm x x = 1 ∨ L.integralForm x x = -1) := by
  obtain ⟨x, hx, hnorm⟩ := exists_ne_zero_abs_integralForm_lt_two L hU hd h4
  have hb := abs_lt.mp hnorm
  exact ⟨x, hx, by omega⟩

end TauCeti.IntegralLattice
