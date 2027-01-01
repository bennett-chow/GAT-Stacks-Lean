/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.AntipodalQuotient
public import Smoothability.Kummer.ResolutionProper
public import Smoothability.Kummer.ResolutionRegular
public import Smoothability.Kummer.ResolutionSmooth
public import Smoothability.Kummer.ResolutionSimplyConnected

/-! # Resolution of the actual antipodal orbit space -/

public section
noncomputable section

namespace Smoothability.Kummer

/-- The singular orbit of the origin in the actual antipodal quotient. -/
@[expose] def antipodalVertex : AntipodalQuotient := Quotient.mk _ 0

@[simp]
theorem antipodalQuotientHomeomorph_vertex :
    antipodalQuotientHomeomorph antipodalVertex = coneVertex := by
  apply Subtype.ext
  simp [antipodalVertex, quadraticMap, coneVertex]

instance : T2Space AntipodalQuotient := antipodalQuotientHomeomorph.symm.t2Space

/-- The resolution map with its target expressed as the actual orbit space. -/
@[expose] def antipodalResolutionMap : C(Resolution, AntipodalQuotient) :=
  ⟨fun x => antipodalQuotientHomeomorph.symm (resolutionMap x),
    antipodalQuotientHomeomorph.symm.continuous.comp resolutionMap.continuous⟩

@[simp]
theorem antipodalQuotientHomeomorph_resolutionMap (x : Resolution) :
    antipodalQuotientHomeomorph (antipodalResolutionMap x) = resolutionMap x :=
  antipodalQuotientHomeomorph.apply_symm_apply _

theorem isProperMap_antipodalResolutionMap : IsProperMap antipodalResolutionMap :=
  antipodalQuotientHomeomorph.symm.isProperMap.comp isProperMap_resolutionMap

theorem antipodalResolutionMap_surjective : Function.Surjective antipodalResolutionMap :=
  antipodalQuotientHomeomorph.symm.surjective.comp resolutionMap_surjective

@[simp]
theorem antipodalResolutionMap_eq_vertex_iff (x : Resolution) :
    antipodalResolutionMap x = antipodalVertex ↔ resolutionMap x = coneVertex := by
  rw [← antipodalQuotientHomeomorph.injective.eq_iff,
    antipodalQuotientHomeomorph_resolutionMap, antipodalQuotientHomeomorph_vertex]

/-- The nonsingular part of the actual antipodal quotient. -/
abbrev RegularAntipodalQuotient := {x : AntipodalQuotient // x ≠ antipodalVertex}

/-- The cone identification respects the actual singular orbit. -/
@[expose] def regularAntipodalHomeomorph : RegularAntipodalQuotient ≃ₜ RegularCone :=
  antipodalQuotientHomeomorph.subtype fun x => by
    rw [← antipodalQuotientHomeomorph_vertex]
    exact antipodalQuotientHomeomorph.injective.ne_iff.symm

/-- The actual local replacement agrees with the orbit space off the exceptional fibre. -/
@[expose] def antipodalResolutionRegularHomeomorph :
    ResolutionOffExceptional ≃ₜ RegularAntipodalQuotient :=
  resolutionRegularHomeomorph.trans regularAntipodalHomeomorph.symm

@[simp]
theorem antipodalResolutionRegularHomeomorph_apply (x : ResolutionOffExceptional) :
    (antipodalResolutionRegularHomeomorph x).1 = antipodalResolutionMap x.1 := rfl

end Smoothability.Kummer
