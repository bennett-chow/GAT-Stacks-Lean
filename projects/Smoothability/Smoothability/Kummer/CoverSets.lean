/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.LocalReflection
public import Smoothability.Topology.FiniteStarCover

/-! # The actual finite open cover by regular and resolved pieces -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

theorem isOpenEmbedding_resolutionPieceInclusion (i : TorusFixedIndex) :
    IsOpenEmbedding (resolutionPieceInclusion i) :=
  (OpenGluing.isOpenEmbedding_right kummerGluing).comp IsOpenEmbedding.sigmaMk

/-- Distinct bounded resolution pieces have disjoint images in the actual surface. -/
theorem resolutionPieceInclusion_ranges_pairwiseDisjoint :
    Pairwise fun i j => Disjoint (range (resolutionPieceInclusion i))
      (range (resolutionPieceInclusion j)) := by
  intro i j hij
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  apply hij
  exact (congrArg Sigma.fst
    ((OpenGluing.isOpenEmbedding_right kummerGluing).injective hy)).symm

/-- The intersection with one bounded piece is exactly its original punctured domain. -/
theorem range_surfaceLeft_inter_piece (i : TorusFixedIndex) :
    range (OpenGluing.left kummerGluing) ∩ range (resolutionPieceInclusion i) =
      range (fun x : resolutionBallRegular => resolutionPieceInclusion i x.1) := by
  ext z
  constructor
  · rintro ⟨⟨q, hq⟩, ⟨y, rfl⟩⟩
    have hr : y ∈ resolutionBallRegular :=
      resolutionPiecesMap_regular_of_eq q ⟨i, y⟩ (by
        simpa only [resolutionPieceInclusion, ContinuousMap.coe_mk,
          blowdown_left, blowdown_right] using congrArg blowdown hq)
    exact ⟨⟨y, hr⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨resolutionAttachment ⟨i, y⟩, surface_left_attachment i y⟩, ⟨y.1, rfl⟩⟩

theorem isPathConnected_surfaceLeft_inter_piece (i : TorusFixedIndex) :
    IsPathConnected
      (range (OpenGluing.left kummerGluing) ∩ range (resolutionPieceInclusion i)) := by
  rw [range_surfaceLeft_inter_piece]
  exact isPathConnected_range ((resolutionPieceInclusion i).continuous.comp continuous_subtype_val)

theorem isSimplyConnected_range_resolutionPiece (i : TorusFixedIndex) :
    IsSimplyConnected (range (resolutionPieceInclusion i)) :=
  (isOpenEmbedding_resolutionPieceInclusion i).isEmbedding.toHomeomorph.symm.toHomotopyEquiv
    |>.simplyConnectedSpace

theorem surface_finite_cover :
    range (OpenGluing.left kummerGluing) ∪ ⋃ i, range (resolutionPieceInclusion i) = univ := by
  rw [← OpenGluing.range_left_union_range_right kummerGluing]
  congr 1
  ext x
  constructor
  · intro h
    obtain ⟨i, y, rfl⟩ := mem_iUnion.mp h
    exact ⟨⟨i, y⟩, rfl⟩
  · rintro ⟨⟨i, y⟩, rfl⟩
    exact mem_iUnion.mpr ⟨i, y, rfl⟩

end Smoothability.Kummer
