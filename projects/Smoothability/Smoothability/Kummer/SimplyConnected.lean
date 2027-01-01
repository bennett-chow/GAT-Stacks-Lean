/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.CoverSets
public import Smoothability.Kummer.RegularLoops
public import Smoothability.Topology.SimplyConnectedFromLoops

/-! # Simple connectivity of the actual resolved Kummer surface -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

/-- Every loop in the resolved surface is represented by a loop in its original
regular quotient. The homomorphism is induced by the original open inclusion. -/
theorem fundamentalGroup_surfaceLeft_surjective (q : FreeTorusQuotient) :
    Function.Surjective (FundamentalGroup.map (OpenGluing.left kummerGluing) q) := by
  let A := range (OpenGluing.left kummerGluing)
  let e := OpenGluing.leftHomeomorph kummerGluing
  have hs := fundamentalGroup_map_subtypeVal_surjective_of_finiteStarCover A
    (fun i => range (resolutionPieceInclusion i))
    (OpenGluing.isOpenEmbedding_left kummerGluing).isOpen_range
    (isPathConnected_range (OpenGluing.left kummerGluing).continuous)
    (fun i => (isOpenEmbedding_resolutionPieceInclusion i).isOpen_range)
    isSimplyConnected_range_resolutionPiece isPathConnected_surfaceLeft_inter_piece
    resolutionPieceInclusion_ranges_pairwiseDisjoint surface_finite_cover (e q)
  have he : OpenGluing.left kummerGluing =
      (ContinuousMap.subtypeVal A).comp (ContinuousMap.ofClass e) := rfl
  rw [he, FundamentalGroup.map_comp]
  exact hs.comp (e.toHomotopyEquiv.fundamentalGroup_map_bijective q).surjective

/-- The actual compact smooth Kummer carrier is simply connected. The proof uses
its actual simply connected covering, reflected paths contracted through bounded
resolution pieces, and van Kampen for the sixteen original attachments. -/
instance surface_simplyConnectedSpace : SimplyConnectedSpace Surface :=
  simplyConnectedSpace_of_trivial_surjective_fundamentalGroup_map
    (OpenGluing.left kummerGluing) (Classical.choice inferInstance)
    (fundamentalGroup_surfaceLeft_surjective _)
    (fundamentalGroup_surfaceLeft_range_eq_bot _)

end Smoothability.Kummer
