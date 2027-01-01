/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.Gluing

/-! # Separation of the actual resolved Kummer carrier -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

/-- A resolution point whose blowdown is regular belongs to the actual attachment domain. -/
theorem resolutionPiecesMap_regular_of_eq (x : FreeTorusQuotient) (y : ResolutionPieces)
    (h : freeTorusQuotientInclusion x = resolutionPiecesMap y) :
    y.2 ∈ resolutionBallRegular := by
  intro hy
  have he : antipodalResolutionMap y.2.1 = antipodalVertex :=
    (antipodalResolutionMap_eq_vertex_iff _).mpr hy
  have hs : freeTorusQuotientInclusion x = torusSingularPoint y.1 := by
    rw [h]
    change localTorusQuotientMap y.1 (antipodalResolutionMap y.2.1) = _
    rw [he, localTorusQuotientMap_vertex]
  exact freeTorusQuotientInclusion_not_singular x ⟨y.1, hs.symm⟩

/-- The actual overlap relation is exactly equality of the original blowdown
maps. The diagonal of the Hausdorff torus quotient therefore detects all possible limits. -/
theorem overlapGraph_kummerGluing :
    OpenGluing.overlapGraph kummerGluing =
      {p : FreeTorusQuotient × ResolutionPieces |
        freeTorusQuotientInclusion p.1 = resolutionPiecesMap p.2} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact kummer_blowdown_compatible x
  · rintro h
    let z : ResolutionAttachmentDomains :=
      ⟨p.2.1, ⟨p.2.2, resolutionPiecesMap_regular_of_eq p.1 p.2 h⟩⟩
    have hx : resolutionAttachment z = p.1 := by
      apply freeTorusQuotientInclusion_injective
      exact (inclusion_resolutionAttachment z.1 z.2).trans h.symm
    refine ⟨attachmentHomeomorph z, ?_⟩
    change ((attachmentHomeomorph z).1, (kummerGluing (attachmentHomeomorph z)).1) = p
    rw [kummerGluing_attachment]
    exact Prod.ext hx rfl

theorem isClosed_overlapGraph_kummerGluing : IsClosed (OpenGluing.overlapGraph kummerGluing) := by
  rw [overlapGraph_kummerGluing]
  exact isClosed_eq (freeTorusQuotientInclusion.continuous.comp continuous_fst)
    (resolutionPiecesMap.continuous.comp continuous_snd)

/-- The actual simultaneously resolved quotient is Hausdorff. -/
instance surface_t2Space : T2Space Surface :=
  (OpenGluing.t2Space_iff_isClosed_overlapGraph kummerGluing).mpr
    isClosed_overlapGraph_kummerGluing

/-- Equality across the two types of pieces can be checked on their actual blowdowns. -/
theorem left_eq_right_of_blowdown_eq (x : FreeTorusQuotient) (y : ResolutionPieces)
    (h : freeTorusQuotientInclusion x = resolutionPiecesMap y) :
    OpenGluing.left kummerGluing x = OpenGluing.right kummerGluing y := by
  have hp : (x, y) ∈ OpenGluing.overlapGraph kummerGluing := by
    rw [overlapGraph_kummerGluing]
    exact h
  obtain ⟨z, hz⟩ := hp
  apply (OpenGluing.left_eq_right_iff kummerGluing x y).mpr
  exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩

end Smoothability.Kummer
