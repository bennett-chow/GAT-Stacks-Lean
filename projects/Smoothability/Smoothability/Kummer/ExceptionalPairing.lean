/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.RelativeOrientation
public import Smoothability.Topology.RelativePairingSigma

/-! # The original exceptional block splits into its sixteen actual relative pairings -/

public section
noncomputable section

open CategoryTheory

namespace Smoothability.Kummer

/-- The original bounded resolution relative to its original punctured attachment domain. -/
abbrev resolutionLocalPair : TopPair :=
  TopPair.ofSubset (X := TopCat.of resolutionBall) (resolutionBallRegular : Set resolutionBall)

/-- Disjoint-union pairs and the original gluing pair differ only in the presentation
of the same embedded attachment domain. The ambient map is the identity. -/
@[expose] def resolutionPiecesPairIso :
    TopPair.sigma (fun _ : TorusFixedIndex => resolutionLocalPair) ≅
      OpenGluing.rightRelativePair piecesAttachmentOpen where
  hom := TopPair.ofHom (𝟙 (TopCat.of ResolutionPieces))
    (TopCat.ofHom (ContinuousMap.ofClass piecesInclusionHomeomorph)) (by
      ext x
      rfl)
  inv := TopPair.ofHom (𝟙 (TopCat.of ResolutionPieces))
    (TopCat.ofHom (ContinuousMap.ofClass piecesInclusionHomeomorph.symm)) (by
      ext x
      exact congrArg Subtype.val (piecesInclusionHomeomorph.apply_symm_apply x))
  hom_inv_id := TopPair.hom_ext_of_fst _ rfl
  inv_hom_id := TopPair.hom_ext_of_fst _ rfl

/-- The actual global class restricted to the disjoint union of original local pairs. -/
@[expose] def resolutionSigmaRelativeClass (k : Type) [CommRing k]
    (u : singularModuleHomology k 4 Surface) :
    relativeModuleHomology k
      (TopPair.sigma (fun _ : TorusFixedIndex => resolutionLocalPair)) 4 :=
  TopPair.singularHomologyMap resolutionPiecesPairIso.inv (ModuleCat.of k k) 4
    (OpenGluing.rightRelativeClass kummerGluing k 4 u)

/-- Returning through the actual pair isomorphism recovers the original restricted class. -/
theorem resolutionSigmaRelativeClass_pushforward (k : Type) [CommRing k]
    (u : singularModuleHomology k 4 Surface) :
    TopPair.singularHomologyMap resolutionPiecesPairIso.hom (ModuleCat.of k k) 4
      (resolutionSigmaRelativeClass k u) =
      OpenGluing.rightRelativeClass kummerGluing k 4 u := by
  have h := TopPair.singularHomologyMap_comp
    (R := ModuleCat.of k k) resolutionPiecesPairIso.inv resolutionPiecesPairIso.hom 4
  rw [Iso.inv_hom_id, TopPair.singularHomologyMap_id] at h
  exact (ConcreteCategory.congr_hom h
    (OpenGluing.rightRelativeClass kummerGluing k 4 u)).symm

/-- Each component is extracted from the same actual global fundamental class by the original
excision and disjoint-union maps. No independent orientation of a component is supplied. -/
@[expose] def exceptionalRelativeClass (k : Type) [CommRing k]
    (u : singularModuleHomology k 4 Surface) (i : TorusFixedIndex) :
    relativeModuleHomology k resolutionLocalPair 4 :=
  relativeModuleHomologySigmaProjection k 4 (fun _ : TorusFixedIndex => resolutionLocalPair)
    (resolutionSigmaRelativeClass k u) i

instance resolutionLocalPair_rationalCohomologyOne :
    Subsingleton (singularModuleCohomology ℚ 1 resolutionLocalPair.snd) :=
  (singularModuleEvaluationEquiv 1 ℚ (X := resolutionBallRegular)).injective.subsingleton

instance resolutionLocalPair_rationalCohomologyTwo :
    Subsingleton (singularModuleCohomology ℚ 2 resolutionLocalPair.snd) :=
  (singularModuleEvaluationEquiv 2 ℚ (X := resolutionBallRegular)).injective.subsingleton

local instance resolutionPairCohomologyOne :
    Subsingleton (singularModuleCohomology ℚ 1
      (OpenGluing.rightRelativePair piecesAttachmentOpen).snd) :=
  inferInstanceAs (Subsingleton (singularModuleCohomology ℚ 1 piecesAttachmentOpen))

local instance resolutionPairCohomologyTwo :
    Subsingleton (singularModuleCohomology ℚ 2
      (OpenGluing.rightRelativePair piecesAttachmentOpen).snd) :=
  inferInstanceAs (Subsingleton (singularModuleCohomology ℚ 2 piecesAttachmentOpen))

/-- Changing the presentation of the overlap leaves the original relative pairing unchanged. -/
theorem resolutionRelativePairing_sigma (u : singularModuleHomology ℚ 4 Surface) :
    resolutionRelativePairing u =
      relativeIntersectionForm ℚ
        (TopPair.sigma (fun _ : TorusFixedIndex => resolutionLocalPair))
        (resolutionSigmaRelativeClass ℚ u) := by
  ext a b
  have h := relativeIntersectionForm_naturality ℚ
    (TopPair.sigma (fun _ : TorusFixedIndex => resolutionLocalPair))
    resolutionPiecesPairIso.hom (resolutionSigmaRelativeClass ℚ u) a b
  have hf : TopPair.Hom.fst resolutionPiecesPairIso.hom = 𝟙 (TopCat.of ResolutionPieces) := rfl
  rw [hf] at h
  erw [TopCat.singularCohomologyMap_id, ModuleCat.id_apply] at h
  rw [resolutionSigmaRelativeClass_pushforward] at h
  exact h.symm

/-- The exceptional pairing is the orthogonal sum of sixteen actual local relative pairings,
through the original component restriction maps. Their numerical signs remain to be computed. -/
@[expose] def resolutionRelativePairingComponentsIsometry
    (u : singularModuleHomology ℚ 4 Surface) :
    (resolutionRelativePairing u).IsometryEquiv
      (LinearMap.BilinForm.pi (fun i : TorusFixedIndex =>
        relativeIntersectionForm ℚ resolutionLocalPair (exceptionalRelativeClass ℚ u i))) := by
  rw [resolutionRelativePairing_sigma]
  exact relativeIntersectionSigmaIsometry ℚ
    (fun _ : TorusFixedIndex => resolutionLocalPair) (resolutionSigmaRelativeClass ℚ u)

end Smoothability.Kummer
