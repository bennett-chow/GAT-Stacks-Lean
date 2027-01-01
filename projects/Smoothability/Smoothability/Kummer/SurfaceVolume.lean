/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.RegularVolume
public import Smoothability.Kummer.QuadraticVolume
public import Smoothability.Kummer.SurfaceSmooth
public import Smoothability.Topology.OpenGluingComplexVolume
public import Smoothability.Topology.SmoothSigmaLocalDiffeomorph

/-! # A nowhere-zero holomorphic two-form on the actual resolved Kummer surface

The form descends from the original torus area form and extends through every exceptional
curve. Compatibility uses the actual quadratic blowdown and the original attachment maps.
-/

public section
noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace Smoothability.Kummer

local notation "I" => 𝓘(ℂ, ℂ × ℂ)
open ComplexTwoForm

/-- Forget the component and radius restriction in the original resolution pieces. -/
@[expose] def resolutionPiecesPoint (x : ResolutionPieces) : Resolution := x.2.1

theorem isLocalDiffeomorph_resolutionPiecesPoint :
    IsLocalDiffeomorph I I ∞ resolutionPiecesPoint := by
  intro x
  have hσ : IsLocalDiffeomorphAt I I ∞ (fun z : ResolutionPieces => z.2) x :=
    isLocalDiffeomorph_sigmaSnd x
  exact hσ.comp I Resolution (isLocalDiffeomorph_subtypeVal resolutionBall x.2)

/-- The original blowup volume on all sixteen actual resolution pieces. -/
@[expose] def resolutionPiecesVolumeForm : ComplexTwoForm ResolutionPieces :=
  pullback resolutionPiecesPoint resolutionVolumeForm

theorem resolutionPiecesVolumeForm_isHolomorphic : resolutionPiecesVolumeForm.IsHolomorphic :=
  resolutionVolumeForm_isHolomorphic.pullback _ isLocalDiffeomorph_resolutionPiecesPoint.contMDiff

theorem resolutionPiecesVolumeForm_ne_zero (x : ResolutionPieces) :
    resolutionPiecesVolumeForm x ≠ 0 :=
  pullback_ne_zero _ isLocalDiffeomorph_resolutionPiecesPoint _ x
    (resolutionVolumeForm_ne_zero (resolutionPiecesPoint x))

/-- The original punctured inclusion into the resolution, retaining its component labels. -/
@[expose] def attachmentResolutionPoint (x : ResolutionAttachmentDomains) : Resolution := x.2.1.1

theorem contMDiff_attachmentResolutionPoint : ContMDiff I I ∞ attachmentResolutionPoint :=
  contMDiff_subtype_val.comp (contMDiff_subtype_val.comp contMDiff_sigmaSnd)

/-- The volume forms agree on the original sixteen punctured attachments. -/
theorem resolutionAttachment_volume :
    pullback resolutionAttachment freeQuotientVolumeForm =
      pullback attachmentResolutionPoint resolutionVolumeForm := by
  funext x
  obtain ⟨f, hf, he⟩ := exists_smooth_resolution_lift x.2.1.1 x.2.property
  let g : ResolutionAttachmentDomains → ℂ × ℂ := f ∘ attachmentResolutionPoint
  have hg : ContMDiffAt I I ∞ g x :=
    hf.comp x contMDiff_attachmentResolutionPoint.contMDiffAt
  have hquad : ∀ᶠ y in 𝓝 x, quadraticMap (g y) = resolutionMap (attachmentResolutionPoint y) :=
    contMDiff_attachmentResolutionPoint.continuous.continuousAt he
  have hi : ∀ᶠ y : ResolutionAttachmentDomains in 𝓝 x, y.1 = x.1 := by
    have hU := IsOpenEmbedding.sigmaMk.isOpen_range.mem_nhds
      (show x ∈ range (Sigma.mk (β := fun _ : TorusFixedIndex => resolutionBallRegular) x.1)
        from ⟨x.2, rfl⟩)
    filter_upwards [hU] with y hy
    obtain ⟨z, rfl⟩ := hy
    rfl
  have htorus : ∀ᶠ y in 𝓝 x,
      torusQuotientMk (torusFixedPoint x.1 + torusProjection (g y)) =
        freeTorusQuotientInclusion (resolutionAttachment y) := by
    filter_upwards [hquad, hi] with y hy hyi
    have hq : (Quotient.mk _ (g y) : AntipodalQuotient) =
        antipodalResolutionMap (attachmentResolutionPoint y) := by
      apply antipodalQuotientHomeomorph.injective
      simpa only [antipodalQuotientHomeomorph_mk,
        antipodalQuotientHomeomorph_resolutionMap] using hy
    rw [← localTorusQuotientMap_mk, hq, ← hyi]
    exact (inclusion_resolutionAttachment y.1 y.2).symm
  rw [freeQuotientVolume_of_vectorLift (torusFixedPoint x.1) hg htorus,
    resolutionVolume_of_quadraticLift hg hquad x.2.property]

/-- The original overlap parametrization is a diffeomorphism with its proved inverse. -/
@[expose] def attachmentDiffeomorph :
    ResolutionAttachmentDomains ≃ₘ^∞⟮I, I⟯ freeAttachmentOpen where
  toEquiv := attachmentHomeomorph.toEquiv
  contMDiff_toFun := contMDiff_attachmentHomeomorph
  contMDiff_invFun := contMDiff_attachmentHomeomorph_symm

/-- The actual gluing homeomorphism identifies the two alternating-bundle sections. -/
theorem kummerGluing_volume :
    pullback (Subtype.val : freeAttachmentOpen → FreeTorusQuotient) freeQuotientVolumeForm =
      pullback ((Subtype.val : piecesAttachmentOpen → ResolutionPieces) ∘ kummerGluing)
        resolutionPiecesVolumeForm := by
  apply pullback_injective attachmentDiffeomorph attachmentDiffeomorph.isLocalDiffeomorph
    attachmentDiffeomorph.surjective
  have hA : MDifferentiable I I attachmentDiffeomorph :=
    attachmentDiffeomorph.contMDiff.mdifferentiable (by simp)
  have hU : MDifferentiable I I (Subtype.val : freeAttachmentOpen → FreeTorusQuotient) :=
    (isLocalDiffeomorph_subtypeVal freeAttachmentOpen).mdifferentiable (by simp)
  have hV : MDifferentiable I I
      ((Subtype.val : piecesAttachmentOpen → ResolutionPieces) ∘ kummerGluing) :=
    (contMDiff_subtype_val.comp contMDiff_kummerGluing).mdifferentiable (by simp)
  rw [← pullback_comp _ _ hA hU, ← pullback_comp _ _ hA hV]
  have hleft : (Subtype.val : freeAttachmentOpen → FreeTorusQuotient) ∘ attachmentDiffeomorph =
      resolutionAttachment := rfl
  have hright : ((Subtype.val : piecesAttachmentOpen → ResolutionPieces) ∘ kummerGluing) ∘
      attachmentDiffeomorph = resolutionPiecesInclusion := by
    funext x
    exact congrArg Subtype.val (kummerGluing_attachment x)
  rw [hleft, hright, resolutionPiecesVolumeForm,
    ← pullback_comp _ _ (contMDiff_resolutionPiecesInclusion.mdifferentiable (by simp))
      (isLocalDiffeomorph_resolutionPiecesPoint.mdifferentiable (by simp))]
  exact resolutionAttachment_volume

/-- A single holomorphic volume form on the original compact resolved Kummer carrier. -/
@[expose] def surfaceVolumeForm : ComplexTwoForm Surface :=
  OpenGluing.complexForm kummerGluing contMDiff_kummerGluing contMDiff_kummerGluing_symm
    freeQuotientVolumeForm resolutionPiecesVolumeForm

theorem surfaceVolumeForm_pullback_left :
    pullback (OpenGluing.left kummerGluing) surfaceVolumeForm = freeQuotientVolumeForm :=
  OpenGluing.complexForm_pullback_left _ _ _ _ _ kummerGluing_volume

theorem surfaceVolumeForm_pullback_right :
    pullback (OpenGluing.right kummerGluing) surfaceVolumeForm = resolutionPiecesVolumeForm :=
  OpenGluing.complexForm_pullback_right _ _ _ _ _ kummerGluing_volume

/-- Holomorphicity is asserted in the original alternating cotangent bundle of the surface. -/
theorem surfaceVolumeForm_isHolomorphic : surfaceVolumeForm.IsHolomorphic :=
  OpenGluing.complexForm_isHolomorphic _ _ _ _ _ kummerGluing_volume
    freeQuotientVolumeForm_isHolomorphic resolutionPiecesVolumeForm_isHolomorphic

/-- The form is nonzero at every point, including all sixteen exceptional curves. -/
theorem surfaceVolumeForm_ne_zero (x : Surface) : surfaceVolumeForm x ≠ 0 :=
  OpenGluing.complexForm_ne_zero _ _ _ _ _ kummerGluing_volume
    freeQuotientVolumeForm_ne_zero resolutionPiecesVolumeForm_ne_zero x

/-- The original Kummer surface admits a nowhere-zero holomorphic complex two-form. -/
theorem surface_exists_holomorphic_volume :
    ∃ η : ComplexTwoForm Surface, η.IsHolomorphic ∧ ∀ x, η x ≠ 0 :=
  ⟨surfaceVolumeForm, surfaceVolumeForm_isHolomorphic, surfaceVolumeForm_ne_zero⟩

end Smoothability.Kummer
