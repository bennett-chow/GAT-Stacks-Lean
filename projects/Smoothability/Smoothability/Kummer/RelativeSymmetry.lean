/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.PartialConjugation
public import Smoothability.Kummer.RelativeUniqueness
public import Smoothability.Topology.RelativePairingNaturality

/-! # The actual symmetry of the regular relative pair -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability.Kummer

/-- Partial conjugation acts on the original regular piece together with its original overlap. -/
@[expose] def regularPartialConjugationPairIso :
    OpenGluing.leftRelativePair freeAttachmentOpen ≅
      OpenGluing.leftRelativePair freeAttachmentOpen :=
  TopPair.ofSubsetIso regularPartialConjugation fun x =>
    (regularPartialConjugation_mem_overlap_iff x).symm

/-- The induced map of actual relative homology is an equivalence in every degree. -/
@[expose] def regularPartialConjugationHomologyEquiv (k : Type) [CommRing k] (n : ℕ) :
    relativeModuleHomology k (OpenGluing.leftRelativePair freeAttachmentOpen) n ≃ₗ[k]
      relativeModuleHomology k (OpenGluing.leftRelativePair freeAttachmentOpen) n :=
  (show relativeModuleHomology k (OpenGluing.leftRelativePair freeAttachmentOpen) n ≅
      relativeModuleHomology k (OpenGluing.leftRelativePair freeAttachmentOpen) n from
    { hom := TopPair.singularHomologyMap regularPartialConjugationPairIso.hom (ModuleCat.of k k) n
      inv := TopPair.singularHomologyMap regularPartialConjugationPairIso.inv (ModuleCat.of k k) n
      hom_inv_id := by
        rw [← TopPair.singularHomologyMap_comp, Iso.hom_inv_id, TopPair.singularHomologyMap_id]
      inv_hom_id := by
        rw [← TopPair.singularHomologyMap_comp, Iso.inv_hom_id,
          TopPair.singularHomologyMap_id] }).toLinearEquiv

local instance regularPairCohomologyOne :
    Subsingleton (singularModuleCohomology ℚ 1
      (OpenGluing.leftRelativePair freeAttachmentOpen).snd) :=
  inferInstanceAs (Subsingleton (singularModuleCohomology ℚ 1 freeAttachmentOpen))

local instance regularPairCohomologyTwo :
    Subsingleton (singularModuleCohomology ℚ 2
      (OpenGluing.leftRelativePair freeAttachmentOpen).snd) :=
  inferInstanceAs (Subsingleton (singularModuleCohomology ℚ 2 freeAttachmentOpen))

/-- The original relative pairing transforms by the actual pushforward of its top class. -/
theorem regularRelativePairing_conjugation (u : singularModuleHomology ℚ 4 Surface)
    (a b : singularModuleCohomology ℚ 2 FreeTorusQuotient) :
    regularRelativePairing u
      (singularModuleCohomologyMap ℚ 2 (ContinuousMap.ofClass regularPartialConjugation) a)
      (singularModuleCohomologyMap ℚ 2 (ContinuousMap.ofClass regularPartialConjugation) b) =
    relativeIntersectionForm ℚ (OpenGluing.leftRelativePair freeAttachmentOpen)
      (regularPartialConjugationHomologyEquiv ℚ 4
        (OpenGluing.leftRelativeClass kummerGluing ℚ 4 u)) a b := by
  have h := relativeIntersectionForm_naturality ℚ
    (OpenGluing.leftRelativePair freeAttachmentOpen) regularPartialConjugationPairIso.hom
    (OpenGluing.leftRelativeClass kummerGluing ℚ 4 u) a b
  have hf : TopPair.Hom.fst regularPartialConjugationPairIso.hom =
      TopCat.ofHom (ContinuousMap.ofClass regularPartialConjugation) := by
    erw [regularPartialConjugationPairIso, TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst]
  rw [hf] at h
  exact h

end Smoothability.Kummer
