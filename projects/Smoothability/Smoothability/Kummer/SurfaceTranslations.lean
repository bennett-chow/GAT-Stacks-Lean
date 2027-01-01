/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.HalfPeriodTranslations
public import Smoothability.Kummer.CoverSets

/-! # Half-period translations of the original resolved Kummer surface -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

variable (a : Torus) (ha : -a = a)

/-- Permute the original resolution pieces while retaining every local point. -/
@[expose] def resolutionPiecesHalfTranslation : C(ResolutionPieces, ResolutionPieces) where
  toFun x := ⟨torusFixedTranslation a ha x.1, x.2⟩
  continuous_toFun := continuous_sigma fun i => by
    exact (ContinuousMap.sigmaMk (X := fun _ : TorusFixedIndex => resolutionBall)
      (torusFixedTranslation a ha i)).continuous

theorem halfTranslation_gluing_compatible (x : freeAttachmentOpen) :
    OpenGluing.left kummerGluing (regularHalfTranslation a ha x.val) =
      OpenGluing.right kummerGluing
        (resolutionPiecesHalfTranslation a ha (kummerGluing x).val) := by
  obtain ⟨⟨i, y⟩, rfl⟩ := attachmentHomeomorph.surjective x
  rw [kummerGluing_attachment]
  change OpenGluing.left kummerGluing
      (regularHalfTranslation a ha (singularRegularChart i (resolutionBallRegularHomeomorph y))) =
    OpenGluing.right kummerGluing ⟨torusFixedTranslation a ha i, y.val⟩
  rw [regularHalfTranslation_singularRegularChart]
  exact surface_left_attachment _ _

/-- The actual surface map descended from translation and the original resolution coordinates. -/
@[expose] def surfaceHalfTranslationMap : C(Surface, Surface) :=
  OpenGluing.desc kummerGluing
    ((OpenGluing.left kummerGluing).comp (ContinuousMap.ofClass (regularHalfTranslation a ha)))
    ((OpenGluing.right kummerGluing).comp (resolutionPiecesHalfTranslation a ha))
    (halfTranslation_gluing_compatible a ha)

@[simp]
theorem surfaceHalfTranslationMap_left (x : FreeTorusQuotient) :
    surfaceHalfTranslationMap a ha (OpenGluing.left kummerGluing x) =
      OpenGluing.left kummerGluing (regularHalfTranslation a ha x) :=
  OpenGluing.desc_left _ _ _ _ _

@[simp]
theorem surfaceHalfTranslationMap_right (i : TorusFixedIndex) (x : resolutionBall) :
    surfaceHalfTranslationMap a ha (OpenGluing.right kummerGluing ⟨i, x⟩) =
      OpenGluing.right kummerGluing ⟨torusFixedTranslation a ha i, x⟩ :=
  OpenGluing.desc_right _ _ _ _ _

theorem surfaceHalfTranslationMap_involutive :
    Function.Involutive (surfaceHalfTranslationMap a ha) := by
  intro x
  have hx : x ∈ range (OpenGluing.left kummerGluing) ∪
      range (OpenGluing.right kummerGluing) := by
    rw [OpenGluing.range_left_union_range_right]
    trivial
  rcases hx with ⟨y, rfl⟩ | ⟨⟨i, y⟩, rfl⟩
  · rw [surfaceHalfTranslationMap_left, surfaceHalfTranslationMap_left,
      regularHalfTranslation_involutive]
  · rw [surfaceHalfTranslationMap_right, surfaceHalfTranslationMap_right,
      torusFixedTranslation_involutive]

/-- An actual involutive homeomorphism of the compact resolved carrier. -/
@[expose] def surfaceHalfTranslation : Surface ≃ₜ Surface where
  toFun := surfaceHalfTranslationMap a ha
  invFun := surfaceHalfTranslationMap a ha
  left_inv := surfaceHalfTranslationMap_involutive a ha
  right_inv := surfaceHalfTranslationMap_involutive a ha
  continuous_toFun := (surfaceHalfTranslationMap a ha).continuous
  continuous_invFun := (surfaceHalfTranslationMap a ha).continuous

theorem surfaceHalfTranslation_left (x : FreeTorusQuotient) :
    surfaceHalfTranslation a ha (OpenGluing.left kummerGluing x) =
      OpenGluing.left kummerGluing (regularHalfTranslation a ha x) :=
  surfaceHalfTranslationMap_left a ha x

theorem surfaceHalfTranslation_piece (i : TorusFixedIndex) (x : resolutionBall) :
    surfaceHalfTranslation a ha (resolutionPieceInclusion i x) =
      resolutionPieceInclusion (torusFixedTranslation a ha i) x :=
  surfaceHalfTranslationMap_right a ha i x

/-- Translation sends each original exceptional sphere to the prescribed translated sphere. -/
theorem surfaceHalfTranslation_exceptional (i : TorusFixedIndex) (x : ExceptionalFibre) :
    surfaceHalfTranslation a ha (exceptionalInclusion i x) =
      exceptionalInclusion (torusFixedTranslation a ha i) x :=
  surfaceHalfTranslation_piece a ha i (exceptionalBallInclusion x)

end Smoothability.Kummer
