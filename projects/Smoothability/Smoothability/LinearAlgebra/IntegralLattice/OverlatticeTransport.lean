/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic

/-!
# Transport of actual overlattices

An isometry of the base lattices transports any overlattice in their common
rational quadratic spaces. The carrier inclusion and equality of ambient
forms are recorded explicitly for subsequent classification arguments.
-/

public section

namespace TauCeti.IntegralLattice.Isometry

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {L : IntegralLattice V} {M : IntegralLattice W}

/-- The ambient equivalence of an inverse lattice isometry is the inverse ambient equivalence. -/
@[simp]
theorem symm_toLinearEquiv (e : Isometry L M) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := by
  apply LinearEquiv.ext
  intro x
  apply e.toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  exact e.apply_symm_apply x

/-- Transporting an overlattice preserves its agreement with the base ambient form. -/
theorem transport_overlattice_form (e : Isometry L M) (N : IntegralLattice V)
    (hform : N.form = L.form) :
    (N.transport e.toLinearEquiv).form = M.form := by
  rw [transport_form, hform]
  apply LinearMap.ext₂
  intro x y
  rw [LinearMap.BilinForm.comp_apply]
  exact e.toIsometryEquiv.symm.map_app y x

/-- Transporting an overlattice preserves inclusion of the base carrier. -/
theorem carrier_le_transport_overlattice (e : Isometry L M) (N : IntegralLattice V)
    (hle : L.carrier ≤ N.carrier) :
    M.carrier ≤ (N.transport e.toLinearEquiv).carrier := by
  rw [transport_carrier, ← e.map_carrier]
  exact Submodule.map_mono hle

end TauCeti.IntegralLattice.Isometry

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Transporting a lattice along an equivalence and back recovers the actual lattice. -/
@[simp]
theorem transport_symm_transport (N : IntegralLattice V) (e : V ≃ₗ[ℚ] W) :
    (N.transport e).transport e.symm = N := by
  apply IntegralLattice.ext
  · rw [transport_carrier, transport_carrier, ← Submodule.map_comp]
    have h : (e.symm.restrictScalars ℤ).toLinearMap.comp
        (e.restrictScalars ℤ).toLinearMap = LinearMap.id := by
      ext x
      exact e.symm_apply_apply x
    rw [h, Submodule.map_id]
  · apply LinearMap.ext₂
    intro x y
    simp only [transport_form, LinearMap.BilinForm.comp_apply, LinearEquiv.symm_symm,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- Transport along a fixed ambient equivalence is injective on actual lattices. -/
theorem transport_injective (e : V ≃ₗ[ℚ] W) :
    Function.Injective (fun N : IntegralLattice V => N.transport e) := by
  intro N P h
  have hh := congrArg (fun L : IntegralLattice W => L.transport e.symm) h
  simpa only [transport_symm_transport] using hh

/-- The reverse transport round trip. -/
@[simp]
theorem transport_transport_symm (N : IntegralLattice W) (e : V ≃ₗ[ℚ] W) :
    (N.transport e.symm).transport e = N := by
  simpa only [LinearEquiv.symm_symm] using transport_symm_transport N e.symm

end TauCeti.IntegralLattice
