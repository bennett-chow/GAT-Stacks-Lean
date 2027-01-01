/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.SurfaceVolume
public import Smoothability.Topology.ComplexTangentVolumeFrames

/-! # Determinant-one frames of the actual Kummer tangent bundle

The frames are homeomorphisms on original tangent-bundle chart domains. The actual transition
operators are continuous and have determinant one on every overlap. A spin lift and the
tangent Wu comparison remain separate geometric obligations.
-/

public section
noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace Smoothability.Kummer

local notation "I" => 𝓘(ℂ, ℂ × ℂ)

/-- A volume-normalized actual tangent-bundle chart, retaining its original source topology. -/
@[expose] def surfaceVolumeFrameHomeomorph (a : Surface) :
    (trivializationAt (ℂ × ℂ) (TangentSpace I) a).source ≃ₜ
      tangentVolumeFrameDomain a × (ℂ × ℂ) :=
  bundleVolumeFrameHomeomorph surfaceVolumeForm surfaceVolumeForm_ne_zero
    surfaceVolumeForm_isHolomorphic.continuous _

/-- The normalized chart maps to the same original point of the surface. -/
theorem surfaceVolumeFrameHomeomorph_fst (a : Surface)
    (p : (trivializationAt (ℂ × ℂ) (TangentSpace I) a).source) :
    ((surfaceVolumeFrameHomeomorph a p).1 : Surface) = p.val.proj :=
  bundleVolumeFrameHomeomorph_fst surfaceVolumeForm surfaceVolumeForm_ne_zero
    surfaceVolumeForm_isHolomorphic.continuous _ p

/-- Its fibre coordinate is the normalized frame of the actual tangent fibre. -/
theorem surfaceVolumeFrameHomeomorph_snd (a : Surface)
    (p : (trivializationAt (ℂ × ℂ) (TangentSpace I) a).source) :
    (surfaceVolumeFrameHomeomorph a p).2 =
      tangentVolumeFrame surfaceVolumeForm surfaceVolumeForm_ne_zero a p.val.proj
        ((trivializationAt (ℂ × ℂ) (TangentSpace I) a).mem_source.mp p.property) p.val.2 :=
  bundleVolumeFrameHomeomorph_snd surfaceVolumeForm surfaceVolumeForm_ne_zero
    surfaceVolumeForm_isHolomorphic.continuous _ p

/-- The normalized actual Kummer tangent transition operator. -/
@[expose] def surfaceVolumeTransition (a b x : Surface) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  tangentVolumeTransition surfaceVolumeForm a b x

/-- The actual transition matrices vary continuously on the original open overlaps. -/
theorem continuousOn_surfaceVolumeTransition (a b : Surface) :
    ContinuousOn (surfaceVolumeTransition a b)
      (tangentVolumeFrameDomain a ∩ tangentVolumeFrameDomain b) :=
  continuousOn_tangentVolumeTransition surfaceVolumeForm surfaceVolumeForm_isHolomorphic
    surfaceVolumeForm_ne_zero a b

/-- The determinant-one condition is proved for every actual tangent overlap. -/
theorem surfaceVolumeTransition_det (a b x : Surface)
    (hx : x ∈ tangentVolumeFrameDomain a ∩ tangentVolumeFrameDomain b) :
    LinearMap.det (surfaceVolumeTransition a b x).toLinearMap = 1 :=
  tangentVolumeTransition_det surfaceVolumeForm surfaceVolumeForm_ne_zero a b x hx

/-- These transitions satisfy the original bundle cocycle law. -/
theorem surfaceVolumeTransition_comp (a b c x : Surface)
    (ha : x ∈ tangentVolumeFrameDomain a) (hb : x ∈ tangentVolumeFrameDomain b)
    (hc : x ∈ tangentVolumeFrameDomain c) :
    (surfaceVolumeTransition b c x).comp (surfaceVolumeTransition a b x) =
      surfaceVolumeTransition a c x :=
  tangentVolumeTransition_comp surfaceVolumeForm surfaceVolumeForm_ne_zero a b c x ha hb hc

end Smoothability.Kummer
