/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.PartialConjugationLocalDegree
public import Smoothability.Kummer.RegularCorePoint
public import Smoothability.Kummer.RegularCovering

/-! # The reflection degree descends through the actual regular covering -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology

namespace Smoothability.Kummer

/-- Partial conjugation preserves exactly the original punctures of the vector cover. -/
theorem vectorPartialConjugation_mem_singular_iff (z : ℂ × ℂ) :
    vectorPartialConjugation z ∈ singularVectorSet ↔ z ∈ singularVectorSet := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, torusPartialConjugation.injective
      ((torusPartialConjugation_fixedPoint i).trans
        (hi.trans (torusPartialConjugation_projection z).symm))⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (torusPartialConjugation_fixedPoint i).symm.trans
      ((congrArg torusPartialConjugation hi).trans (torusPartialConjugation_projection z))⟩

/-- Restrict the original partial conjugation to the actual punctured vector cover. -/
@[expose] def puncturedVectorPartialConjugation : PuncturedVectorSpace ≃ₜ PuncturedVectorSpace :=
  vectorPartialConjugation.subtype fun z =>
    not_congr (vectorPartialConjugation_mem_singular_iff z).symm

/-- This symmetry has order two on the original covering space. -/
theorem puncturedVectorPartialConjugation_involutive :
    Function.Involutive puncturedVectorPartialConjugation := by
  intro z
  apply Subtype.ext
  change vectorPartialConjugation (vectorPartialConjugation z.1) = z.1
  exact vectorPartialConjugation.left_inv z.1

/-- The actual vector-to-quotient covering intertwines the two symmetries. -/
theorem regularVectorProjection_partialConjugation (z : PuncturedVectorSpace) :
    regularVectorProjection (puncturedVectorPartialConjugation z) =
      regularPartialConjugation (regularVectorProjection z) := by
  apply freeTorusQuotientInclusion_injective
  rw [regularPartialConjugation_inclusion]
  change torusQuotientMk (torusProjection (vectorPartialConjugation z.1)) =
    torusQuotientMk (torusPartialConjugation (torusProjection z.1))
  rw [torusPartialConjugation_projection]

/-- A specified lift of the fixed regular core point. -/
@[expose] def regularCoreLift : PuncturedVectorSpace :=
  ⟨((1 / 4 : ℂ), 0), by
    rw [← preimage_freeTorus]
    have hp : torusProjection ((1 / 4 : ℂ), 0) = regularCoreTorusPoint := by
      ext <;> simp [torusProjection, complexPeriodMap, regularCoreTorusPoint]
    change torusProjection ((1 / 4 : ℂ), 0) ∈ TauCeti.freeLocus ℤˣ Torus
    rw [hp]
    exact regularCoreTorusPoint_free⟩

/-- The chosen vector point lies over the specified actual regular core point. -/
theorem regularVectorProjection_coreLift : regularVectorProjection regularCoreLift =
    regularCorePoint := by
  apply freeTorusQuotientInclusion_injective
  change torusQuotientMk (torusProjection ((1 / 4 : ℂ), 0)) =
    torusQuotientMk regularCoreTorusPoint
  congr 1
  ext <;> simp [torusProjection, complexPeriodMap, regularCoreTorusPoint]

/-- The lifted core point is fixed by the original vector symmetry. -/
theorem puncturedVectorPartialConjugation_coreLift :
    puncturedVectorPartialConjugation regularCoreLift = regularCoreLift := by
  apply Subtype.ext
  change vectorPartialConjugation ((1 / 4 : ℂ), 0) = ((1 / 4 : ℂ), 0)
  change (star (1 / 4 : ℂ), (0 : ℂ)) = ((1 / 4 : ℂ), 0)
  apply Prod.ext
  · apply Complex.ext <;> norm_num
  · rfl

/-- Excision transfers the actual vector reflection degree to the punctured covering space. -/
theorem localHomologyHomeomorphMap_puncturedVectorPartialConjugation
    (a : integralRelativeHomology 4 ({regularCoreLift}ᶜ : Set PuncturedVectorSpace)) :
    localHomologyHomeomorphMap 4 puncturedVectorPartialConjugation regularCoreLift
      puncturedVectorPartialConjugation_coreLift a = -a := by
  let i : C(PuncturedVectorSpace, ℂ × ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : IsOpenEmbedding i := isClosed_singularVectorSet.isOpen_compl.isOpenEmbedding_subtypeVal
  have hfix : vectorPartialConjugation (i regularCoreLift) = i regularCoreLift :=
    congrArg Subtype.val puncturedVectorPartialConjugation_coreLift
  have hc : i.comp (ContinuousMap.ofClass puncturedVectorPartialConjugation) =
      (ContinuousMap.ofClass vectorPartialConjugation).comp i := rfl
  exact (localHomologyHomeomorphMap_neg_iff_of_openEmbedding 4 i hi
    puncturedVectorPartialConjugation vectorPartialConjugation regularCoreLift
    puncturedVectorPartialConjugation_coreLift hfix hc).mpr
      (localHomologyHomeomorphMap_vectorPartialConjugation_fixed (i regularCoreLift) hfix) a

/-- The actual regular symmetry has local degree minus one at its specified core point. -/
theorem localHomologyHomeomorphMap_regularPartialConjugation
    (a : integralRelativeHomology 4 ({regularCorePoint}ᶜ : Set FreeTorusQuotient)) :
    localHomologyHomeomorphMap 4 regularPartialConjugation regularCorePoint
      regularPartialConjugation_corePoint a = -a := by
  have hs : regularPartialConjugation (regularVectorProjection regularCoreLift) =
      regularVectorProjection regularCoreLift := by
    rw [regularVectorProjection_coreLift]
    exact regularPartialConjugation_corePoint
  have hc : regularVectorProjection.comp (ContinuousMap.ofClass puncturedVectorPartialConjugation) =
      (ContinuousMap.ofClass regularPartialConjugation).comp regularVectorProjection := by
    apply ContinuousMap.ext
    exact regularVectorProjection_partialConjugation
  have hn := (localHomologyHomeomorphMap_neg_iff_of_localHomeomorph 4 regularVectorProjection
    isCoveringMap_regularVectorProjection.isLocalHomeomorph
    puncturedVectorPartialConjugation regularPartialConjugation
    puncturedVectorPartialConjugation_involutive regularCoreLift
    puncturedVectorPartialConjugation_coreLift hs hc).mp
      localHomologyHomeomorphMap_puncturedVectorPartialConjugation
  exact localHomologyHomeomorphMap_neg_of_eq 4 regularPartialConjugation
    regularVectorProjection_coreLift hs regularPartialConjugation_corePoint hn a

end Smoothability.Kummer
