/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.PuncturedVectorSpace
public import TauCeti.Topology.Covering.Comp
public import TauCeti.Topology.Homotopy.Covering

/-! # The actual simply connected covering of the regular torus quotient -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

/-- The original lattice projection is a covering map, using its actual discrete kernel. -/
theorem isCoveringMap_torusProjection : IsCoveringMap torusProjection := by
  have hq : IsQuotientMap torusProjection :=
    isLocalHomeomorph_torusProjection.isOpenMap.isQuotientMap
      continuous_torusProjection torusProjection_surjective
  have hk : IsDiscrete (torusProjection.ker : Set (ℂ × ℂ)) := by
    apply isLocalHomeomorph_torusProjection.isLocalHomeomorphOn.isDiscrete_of_image
    apply (finite_singleton (0 : Torus)).isDiscrete.mono
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  exact (hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom hk).isCoveringMap

/-- The vector-space punctures are precisely the preimage of the nonfree torus points. -/
theorem preimage_freeTorus :
    torusProjection ⁻¹' (TauCeti.freeLocus ℤˣ Torus : Set Torus) = singularVectorSetᶜ := by
  ext z
  change torusProjection z ∈ TauCeti.freeLocus ℤˣ Torus ↔
    torusProjection z ∉ range torusFixedPoint
  rw [mem_freeTorus_iff]
  constructor
  · rintro hz ⟨i, hi⟩
    exact hz (hi ▸ torusFixedPoint_fixed i)
  · intro hz he
    exact hz (exists_torusFixedPoint _ he)

/-- Restricting the original covering removes exactly the half-period lifts. -/
theorem isCoveringMap_puncturedTorusProjection : IsCoveringMap puncturedTorusProjection := by
  let e : PuncturedVectorSpace ≃ₜ
      ↥(torusProjection ⁻¹' (TauCeti.freeLocus ℤˣ Torus : Set Torus)) :=
    Homeomorph.setCongr preimage_freeTorus.symm
  exact (isCoveringMap_torusProjection.restrictPreimage
    (TauCeti.freeLocus ℤˣ Torus : Set Torus)).comp_homeomorph e

/-- The second projection is the actual free sign-action covering. -/
theorem isCoveringMap_freeTorusQuotientMk :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel ℤˣ FreeTorus)) :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := ℤˣ) (E := FreeTorus)).isCoveringMap

theorem finite_freeTorusQuotient_fibre (q : FreeTorusQuotient) :
    ((Quotient.mk (MulAction.orbitRel ℤˣ FreeTorus)) ⁻¹' {q}).Finite := by
  induction q using Quotient.inductionOn with
  | h x =>
    apply (finite_range (fun u : ℤˣ => u • x)).subset
    intro y hy
    exact Quotient.exact hy

/-- The original vector-to-orbit map, restricted only by the actual punctures. -/
@[expose] def regularVectorProjection : C(PuncturedVectorSpace, FreeTorusQuotient) :=
  ⟨fun z => Quotient.mk _ (puncturedTorusProjection z),
    continuous_quotient_mk'.comp puncturedTorusProjection.continuous⟩

/-- This is a covering with the proved simply connected source, not merely a local homeomorphism. -/
theorem isCoveringMap_regularVectorProjection : IsCoveringMap regularVectorProjection :=
  isCoveringMap_freeTorusQuotientMk.comp isCoveringMap_puncturedTorusProjection
    finite_freeTorusQuotient_fibre

theorem regularVectorProjection_surjective : Function.Surjective regularVectorProjection :=
  Quotient.mk_surjective.comp puncturedTorusProjection_surjective

/-- The actual fundamental-group elements are distinguished by their lifted endpoints. -/
@[expose] def regularQuotientFundamentalGroupEquivFibre (z : PuncturedVectorSpace) :
    FundamentalGroup FreeTorusQuotient (regularVectorProjection z) ≃
      ↥(regularVectorProjection ⁻¹' {regularVectorProjection z}) :=
  isCoveringMap_regularVectorProjection.fundamentalGroupEquivFiber ⟨z, rfl⟩

end Smoothability.Kummer
