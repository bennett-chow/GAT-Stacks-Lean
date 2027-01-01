/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.Swap
public import Smoothability.ConnectedSum.TopBoundary
public import Smoothability.Topology.InversionHomology
public import Smoothability.Topology.CoverSwapDegree

/-! # Swapping the two identical pieces of the actual double reverses top homology -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.ChartConnectedSum

variable {M : Type} [TopologicalSpace M]
  (f : C(Model4, M)) (hf : IsOpenEmbedding f)

/-- The piece-exchange map restricted to the geometric overlap of the double. -/
@[expose] def doubleSwapOverlap :
    C(↥(range (left f hf f hf) ∩ range (right f hf f hf)),
      ↥(range (left f hf f hf) ∩ range (right f hf f hf))) where
  toFun z := ⟨swapMap f hf f hf z,
    mapsTo_swapMap_right f hf f hf z.property.2,
    mapsTo_swapMap_left f hf f hf z.property.1⟩
  continuous_toFun := ((swapMap f hf f hf).continuous.comp continuous_subtype_val).subtype_mk _

/-- In the actual punctured coordinate overlap, piece exchange is radial inversion. -/
theorem doubleSwapOverlap_comp_coordinates :
    (doubleSwapOverlap f hf).comp (ContinuousMap.ofClass (overlapHomeomorph f hf f hf).symm) =
      (ContinuousMap.ofClass (overlapHomeomorph f hf f hf).symm).comp
        (ContinuousMap.ofClass (puncturedInversionHomeomorph (E := Model4))) := by
  ext v
  change swapMap f hf f hf ((overlapHomeomorph f hf f hf).symm v) =
    ((overlapHomeomorph f hf f hf).symm (puncturedInversionHomeomorph v) :
      ChartConnectedSum f hf f hf)
  rw [coe_overlapHomeomorph_symm, coe_overlapHomeomorph_symm, swapMap_left]
  simpa only [puncturedInversionHomeomorph_apply_apply] using
    (left_chart_eq_right_inversion f hf f hf (puncturedInversionHomeomorph v)).symm

/-- Piece exchange acts trivially on every homology group of the overlap. -/
theorem integralHomologyMap_doubleSwapOverlap (n : ℕ) :
    integralSingularHomologyMap n (doubleSwapOverlap f hf) = LinearMap.id := by
  let e := (overlapHomeomorph f hf f hf).symm.toHomotopyEquiv
  apply LinearMap.ext
  intro a
  obtain ⟨b, rfl⟩ := (integralSingularHomologyHomotopyEquiv n e).surjective a
  change integralSingularHomologyMap n (doubleSwapOverlap f hf)
      (integralSingularHomologyMap n e.toFun b) = integralSingularHomologyMap n e.toFun b
  rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
  change integralSingularHomologyMap n
    ((doubleSwapOverlap f hf).comp (ContinuousMap.ofClass (overlapHomeomorph f hf f hf).symm)) b = _
  rw [doubleSwapOverlap_comp_coordinates, integralSingularHomologyMap_comp,
    integralHomologyMap_puncturedInversion, LinearMap.comp_id]
  rfl

variable [T2Space M] [CompactSpace M] [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- The actual self-homeomorphism exchanging the two identical punctured pieces
of the double negates every top-dimensional integral homology class. -/
theorem integralHomologyMap_doubleSwap
    (a : integralSingularHomology 4 (ChartConnectedSum f hf f hf)) :
    integralSingularHomologyMap 4 (swapMap f hf f hf) a = -a := by
  apply homologyMap_eq_neg_of_cover_swap
    (isOpenEmbedding_left f hf f hf).isOpen_range
    (isOpenEmbedding_right f hf f hf).isOpen_range
    (range_left_union_range_right f hf f hf) (swapMap f hf f hf)
    (mapsTo_swapMap_left f hf f hf) (mapsTo_swapMap_right f hf f hf) 3
    (topBoundary_bijective f hf f hf) ?_ a
  have h := integralHomologyMap_doubleSwapOverlap f hf 3
  rw [← LinearMap.comp_id (integralSingularHomologyMap 3 _), ← h,
    ← integralSingularHomologyMap_comp]
  congr 1
  ext z
  exact swapMap_swapMap f hf f hf z.val

end Smoothability.ChartConnectedSum
