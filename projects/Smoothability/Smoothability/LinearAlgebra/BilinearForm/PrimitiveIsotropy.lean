/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.PrimitiveIsotropy

/-! # Primitive isotropy for abstract indefinite perfect integral forms -/

public section

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- An indefinite symmetric perfect integral form has a primitive isotropic vector. -/
theorem exists_primitive_isotropic_of_indefinite (B : LinearMap.BilinForm ℤ M)
    (hB : B.IsSymm) [B.IsPerfPair]
    (hpos : ∃ x : M, 0 < B x x) (hneg : ∃ x : M, B x x < 0) :
    ∃ x : M, TauCeti.IsPrimitive x ∧ B x x = 0 := by
  let L := TauCeti.IntegralLattice.ofIntegralForm B hB
  let e := TauCeti.IntegralLattice.ofIntegralForm.carrierIsometry B hB
  have hI : L.IsIndefinite := by
    apply L.isIndefinite_iff_exists_integral_pos_and_neg.mpr
    constructor
    · obtain ⟨x, hx⟩ := hpos
      have hform : L.integralForm (e x) (e x) = B x x := e.map_app x x
      exact ⟨e x, hform ▸ hx⟩
    · obtain ⟨x, hx⟩ := hneg
      have hform : L.integralForm (e x) (e x) = B x x := e.map_app x x
      exact ⟨e x, hform ▸ hx⟩
  obtain ⟨y, hy, hyy⟩ := L.exists_primitive_isotropic_of_indefinite
    (TauCeti.IntegralLattice.isUnimodular_ofIntegralForm B hB) hI
  refine ⟨e.symm y, ?_, ?_⟩
  · change TauCeti.IsPrimitive (e.symm.toLinearEquiv y)
    exact e.symm.toLinearEquiv.isPrimitive_iff.mpr hy
  · simpa only [e.symm.map_app] using hyy

end LinearMap.BilinForm
