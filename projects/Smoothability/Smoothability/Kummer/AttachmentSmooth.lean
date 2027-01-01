/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.Gluing
public import Smoothability.Kummer.ResolutionSmoothLifts
public import Smoothability.Kummer.TorusSmoothLifts
public import Smoothability.Topology.SmoothSigma

/-! # Holomorphicity of the actual punctured Kummer attachment -/

public section
noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace Smoothability.Kummer

@[simp]
theorem attachmentHomeomorph_val (x : ResolutionAttachmentDomains) :
    (attachmentHomeomorph x).1 = resolutionAttachment x := rfl

@[simp]
theorem piecesInclusionHomeomorph_val (x : ResolutionAttachmentDomains) :
    (piecesInclusionHomeomorph x).1 = resolutionPiecesInclusion x := rfl

/-- Each original local attachment is holomorphic, with its original point map. -/
theorem contMDiff_resolutionAttachment_component (i : TorusFixedIndex) :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (fun x : resolutionBallRegular => resolutionAttachment ⟨i, x⟩) := by
  intro x
  obtain ⟨f, hf, he⟩ := exists_smooth_resolution_lift x.1.1 x.property
  let g : resolutionBallRegular → ℂ × ℂ := fun y => f y.1.1
  have hval : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (fun y : resolutionBallRegular => y.1.1) :=
    contMDiff_subtype_val.comp contMDiff_subtype_val
  have hg : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ g x :=
    hf.comp x hval.contMDiffAt
  let t : resolutionBallRegular → Torus := fun y => torusFixedPoint i + torusProjection (g y)
  have ht : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ t x :=
    (contMDiff_torus_addLeft (torusFixedPoint i)).contMDiffAt.comp x
      (contMDiff_torusProjection.contMDiffAt.comp x hg)
  apply contMDiffAt_freeQuotient_of_torusLift ht
  have hquad : ∀ᶠ y : resolutionBallRegular in 𝓝 x,
      quadraticMap (g y) = resolutionMap y.1.1 := hval.continuous.continuousAt he
  filter_upwards [hquad] with y hy
  have hq : (Quotient.mk _ (g y) : AntipodalQuotient) = antipodalResolutionMap y.1.1 := by
    apply antipodalQuotientHomeomorph.injective
    simpa only [antipodalQuotientHomeomorph_mk, antipodalQuotientHomeomorph_resolutionMap]
      using hy
  change torusQuotientMk (torusFixedPoint i + torusProjection (g y)) = _
  rw [← localTorusQuotientMap_mk, hq]
  exact (inclusion_resolutionAttachment i y).symm

/-- The simultaneous sixteen-component attachment is holomorphic. -/
theorem contMDiff_resolutionAttachment :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ resolutionAttachment :=
  (contMDiff_sigma_iff resolutionAttachment).mpr contMDiff_resolutionAttachment_component

/-- The range-valued attachment retains the same smooth map. -/
theorem contMDiff_attachmentHomeomorph :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ attachmentHomeomorph := by
  apply (ContMDiff.subtypeVal_comp_iff freeAttachmentOpen _).mp
  exact contMDiff_resolutionAttachment

/-- The actual inverse attachment is holomorphic. The proof lifts through the
original torus covering and reconstructs resolution coordinates by rational formulas. -/
theorem contMDiff_attachmentHomeomorph_symm :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ attachmentHomeomorph.symm := by
  intro x
  let p : freeAttachmentOpen → ResolutionAttachmentDomains := attachmentHomeomorph.symm
  have hp : Continuous p := attachmentHomeomorph.symm.continuous
  have hattach (y : freeAttachmentOpen) : resolutionAttachment (p y) = y.1 :=
    congrArg Subtype.val (attachmentHomeomorph.apply_symm_apply y)
  let i := (p x).1
  obtain ⟨z, hz⟩ := quadraticMap_surjective (resolutionMap (p x).2.1.1)
  have hq : (Quotient.mk _ z : AntipodalQuotient) = antipodalResolutionMap (p x).2.1.1 := by
    apply antipodalQuotientHomeomorph.injective
    simpa only [antipodalQuotientHomeomorph_mk, antipodalQuotientHomeomorph_resolutionMap] using hz
  have hzsmall : ‖z‖ < 1 / 4 := by
    rw [← antipodalNorm_mk, hq]
    exact (p x).2.1.property
  have hzq : torusQuotientMk (torusFixedPoint i + torusProjection z) =
      freeTorusQuotientInclusion x.1 := by
    rw [← localTorusQuotientMap_mk, hq]
    exact (inclusion_resolutionAttachment i (p x).2).symm.trans
      (congrArg freeTorusQuotientInclusion (hattach x))
  obtain ⟨g, hg, hgx, hge⟩ := exists_smooth_quotient_vector_lift
    (f := (Subtype.val : freeAttachmentOpen → FreeTorusQuotient))
    contMDiff_subtype_val.contMDiffAt i z hzq
  have hgsmall : ∀ᶠ y in 𝓝 x, ‖g y‖ < 1 / 4 :=
    hg.continuousAt.norm (isOpen_Iio.mem_nhds (by simpa only [mem_Iio, hgx] using hzsmall))
  have hcomponent : ∀ᶠ y in 𝓝 x, (p y).1 = i := by
    have hne : ∀ᶠ y in 𝓝 x,
        p y ∈ range (Sigma.mk (β := fun _ : TorusFixedIndex => resolutionBallRegular) i) :=
      hp.continuousAt (IsOpenEmbedding.sigmaMk.isOpen_range.mem_nhds ⟨(p x).2, rfl⟩)
    filter_upwards [hne] with y hy
    obtain ⟨v, hv⟩ := hy
    exact (congrArg Sigma.fst hv).symm
  have he : ∀ᶠ y in 𝓝 x, quadraticMap (g y) = resolutionMap (p y).2.1.1 := by
    filter_upwards [hge, hgsmall, hcomponent] with y hy hys hyi
    have hmaps : localTorusQuotientMap i (Quotient.mk _ (g y)) =
        localTorusQuotientMap i (antipodalResolutionMap (p y).2.1.1) := by
      rw [localTorusQuotientMap_mk, hy, ← hattach y]
      exact (inclusion_resolutionAttachment (p y).1 (p y).2).trans
        (congrArg (fun j => localTorusQuotientMap j
          (antipodalResolutionMap (p y).2.1.1)) hyi)
    have hq' := ((localTorusQuotientMap_eq_iff i i
      (by simpa only [antipodalNorm_mk] using hys) (p y).2.1.property).mp hmaps).2
    simpa only [antipodalQuotientHomeomorph_mk,
      antipodalQuotientHomeomorph_resolutionMap] using congrArg antipodalQuotientHomeomorph hq'
  have hs : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (fun y => (p y).2.1.1) x :=
    contMDiffAt_of_quadratic_lift hg he (p x).2.property
  have hs' : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (fun y => (p y).2) x := by
    apply (ContMDiffAt.subtypeVal_comp_iff resolutionBallRegular _ x).mp
    apply (ContMDiffAt.subtypeVal_comp_iff resolutionBall _ x).mp
    exact hs
  exact contMDiffAt_sigma_of_snd hp.continuousAt hs'

/-- Inclusion of the sixteen punctured domains is smooth in the original sigma atlases. -/
theorem contMDiff_resolutionPiecesInclusion :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ resolutionPiecesInclusion := by
  apply (contMDiff_sigma_iff _).mpr
  intro i
  exact (contMDiff_sigmaMk i).comp contMDiff_subtype_val

theorem contMDiff_piecesInclusionHomeomorph :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ piecesInclusionHomeomorph := by
  apply (ContMDiff.subtypeVal_comp_iff piecesAttachmentOpen _).mp
  exact contMDiff_resolutionPiecesInclusion

theorem contMDiff_piecesInclusionHomeomorph_symm :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ piecesInclusionHomeomorph.symm := by
  have hsnd : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (fun z : ResolutionPieces => z.2) :=
    (contMDiff_sigma_iff _).mpr (fun _ => contMDiff_id)
  have he (y : piecesAttachmentOpen) :
      (piecesInclusionHomeomorph.symm y).2.1 = y.1.2 := by
    have h := congrArg Subtype.val (piecesInclusionHomeomorph.apply_symm_apply y)
    exact congrArg (fun z : ResolutionPieces => z.2) h
  intro x
  apply contMDiffAt_sigma_of_snd piecesInclusionHomeomorph.symm.continuous.continuousAt
  apply (ContMDiffAt.subtypeVal_comp_iff resolutionBallRegular _ x).mp
  have h : (fun y : piecesAttachmentOpen => (piecesInclusionHomeomorph.symm y).2.1) =
      fun y => y.1.2 := funext he
  change ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
    (fun y : piecesAttachmentOpen => (piecesInclusionHomeomorph.symm y).2.1) x
  rw [h]
  exact (hsnd.comp contMDiff_subtype_val).contMDiffAt

/-- The original overlap homeomorphism is holomorphic. -/
theorem contMDiff_kummerGluing :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ kummerGluing :=
  contMDiff_piecesInclusionHomeomorph.comp contMDiff_attachmentHomeomorph_symm

/-- Its original inverse is holomorphic as well. -/
theorem contMDiff_kummerGluing_symm :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ kummerGluing.symm :=
  contMDiff_attachmentHomeomorph.comp contMDiff_piecesInclusionHomeomorph_symm

end Smoothability.Kummer
