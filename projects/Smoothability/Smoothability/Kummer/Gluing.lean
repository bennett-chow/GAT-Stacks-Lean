/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionBall

/-! # Simultaneous gluing of the sixteen actual local resolutions -/

public section
noncomputable section

open Set Topology TopologicalSpace

namespace Smoothability.Kummer

/-- The sixteen bounded resolutions, with the disjoint-union topology. -/
abbrev ResolutionPieces := Σ _ : TorusFixedIndex, resolutionBall

/-- Their actual punctured attachment domains. -/
abbrev ResolutionAttachmentDomains := Σ _ : TorusFixedIndex, resolutionBallRegular

/-- Inclusion of the punctured domains in their original resolution pieces. -/
@[expose] def resolutionPiecesInclusion : C(ResolutionAttachmentDomains, ResolutionPieces) where
  toFun := Sigma.map id (fun _ => Subtype.val)
  continuous_toFun := Continuous.sigma_map (fun _ => continuous_subtype_val)

theorem isOpenEmbedding_resolutionPiecesInclusion : IsOpenEmbedding resolutionPiecesInclusion := by
  change IsOpenEmbedding (Sigma.map
    (β₁ := fun _ : TorusFixedIndex => resolutionBallRegular)
    (β₂ := fun _ : TorusFixedIndex => resolutionBall) id
    (fun _ : TorusFixedIndex => (Subtype.val : resolutionBallRegular → resolutionBall)))
  exact (Topology.isOpenEmbedding_sigmaMap Function.injective_id).mpr
    (fun _ => resolutionBallRegular.isOpen.isOpenEmbedding_subtypeVal)

/-- The actual maps attaching each punctured resolution to the regular torus quotient. -/
@[expose] def resolutionAttachment : C(ResolutionAttachmentDomains, FreeTorusQuotient) where
  toFun z := singularRegularChart z.1 (resolutionBallRegularHomeomorph z.2)
  continuous_toFun := continuous_sigma fun i =>
    (singularRegularChart i).continuous.comp resolutionBallRegularHomeomorph.continuous

@[simp]
theorem inclusion_resolutionAttachment (i : TorusFixedIndex) (x : resolutionBallRegular) :
    freeTorusQuotientInclusion (resolutionAttachment ⟨i, x⟩) =
      localTorusQuotientMap i (antipodalResolutionMap x.1.1) :=
  freeTorusQuotientInclusion_singularRegularChart i (resolutionBallRegularHomeomorph x)

theorem resolutionAttachment_injective : Function.Injective resolutionAttachment := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have he := congrArg freeTorusQuotientInclusion h
  rw [inclusion_resolutionAttachment, inclusion_resolutionAttachment] at he
  obtain ⟨hij, hxy⟩ := (localTorusQuotientMap_eq_iff i j x.1.property y.1.property).mp he
  subst j
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  apply resolutionMap_injective_away_vertex x.property
  simpa only [antipodalQuotientHomeomorph_resolutionMap] using
    congrArg antipodalQuotientHomeomorph hxy

theorem isOpenEmbedding_resolutionAttachment : IsOpenEmbedding resolutionAttachment := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    resolutionAttachment.continuous resolutionAttachment_injective
  apply isOpenMap_sigma.mpr
  intro i
  exact (isOpenEmbedding_singularRegularChart i).isOpenMap.comp
    resolutionBallRegularHomeomorph.isOpenMap

/-- The union of the actual punctured neighbourhoods in the free quotient. -/
@[expose] def freeAttachmentOpen : Opens FreeTorusQuotient :=
  ⟨range resolutionAttachment, isOpenEmbedding_resolutionAttachment.isOpen_range⟩

/-- The corresponding open subset of the sixteen local resolution pieces. -/
@[expose] def piecesAttachmentOpen : Opens ResolutionPieces :=
  ⟨range resolutionPiecesInclusion, isOpenEmbedding_resolutionPiecesInclusion.isOpen_range⟩

@[expose] def attachmentHomeomorph : ResolutionAttachmentDomains ≃ₜ freeAttachmentOpen :=
  isOpenEmbedding_resolutionAttachment.isEmbedding.toHomeomorph

@[expose] def piecesInclusionHomeomorph : ResolutionAttachmentDomains ≃ₜ piecesAttachmentOpen :=
  isOpenEmbedding_resolutionPiecesInclusion.isEmbedding.toHomeomorph

/-- The actual gluing homeomorphism retains the original punctured resolution
maps and the original torus quotient charts. -/
@[expose] def kummerGluing : freeAttachmentOpen ≃ₜ piecesAttachmentOpen :=
  attachmentHomeomorph.symm.trans piecesInclusionHomeomorph

@[simp]
theorem kummerGluing_attachment (x : ResolutionAttachmentDomains) :
    kummerGluing (attachmentHomeomorph x) = piecesInclusionHomeomorph x :=
  congrArg piecesInclusionHomeomorph (attachmentHomeomorph.symm_apply_apply x)

/-- The actual space obtained by replacing all sixteen singular torus orbits
with the bounded resolutions, glued along their punctured complements. -/
abbrev Surface := OpenGluing kummerGluing

/-- Blowdown on the sixteen resolution pieces. -/
@[expose] def resolutionPiecesMap : C(ResolutionPieces, TorusQuotient) where
  toFun z := localTorusQuotientMap z.1 (antipodalResolutionMap z.2.1)
  continuous_toFun := continuous_sigma fun i =>
    (localTorusQuotientMap i).continuous.comp
      (antipodalResolutionMap.continuous.comp continuous_subtype_val)

theorem kummer_blowdown_compatible (x : freeAttachmentOpen) :
    freeTorusQuotientInclusion x.1 = resolutionPiecesMap (kummerGluing x).1 := by
  obtain ⟨z, rfl⟩ := attachmentHomeomorph.surjective x
  rw [kummerGluing_attachment]
  exact inclusion_resolutionAttachment z.1 z.2

/-- The original quotient map, extended over each actual exceptional fibre. -/
@[expose] def blowdown : C(Surface, TorusQuotient) :=
  OpenGluing.desc kummerGluing freeTorusQuotientInclusion resolutionPiecesMap
    kummer_blowdown_compatible

@[simp]
theorem blowdown_left (x : FreeTorusQuotient) :
    blowdown (OpenGluing.left kummerGluing x) = freeTorusQuotientInclusion x :=
  OpenGluing.desc_left _ _ _ _ _

@[simp]
theorem blowdown_right (x : ResolutionPieces) :
    blowdown (OpenGluing.right kummerGluing x) = resolutionPiecesMap x :=
  OpenGluing.desc_right _ _ _ _ _

end Smoothability.Kummer
