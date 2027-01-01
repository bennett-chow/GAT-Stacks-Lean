/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexTwoForm
public import Smoothability.Topology.BundleVolumeFrames

/-! # Volume-normalized frames in the original complex tangent bundle -/

public section
noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace Smoothability

local notation "I" => 𝓘(ℂ, ℂ × ℂ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M]
  [IsManifold I 1 M]

/-- The domain of an original local frame of the actual complex tangent bundle. -/
@[expose] def tangentVolumeFrameDomain (a : M) : Set M :=
  (trivializationAt (ℂ × ℂ) (TangentSpace I) a).baseSet

/-- These actual domains form an open cover. -/
theorem tangentVolumeFrameDomain_open (a : M) : IsOpen (tangentVolumeFrameDomain a) :=
  (trivializationAt (ℂ × ℂ) (TangentSpace I) a).open_baseSet

theorem mem_tangentVolumeFrameDomain (a : M) : a ∈ tangentVolumeFrameDomain a :=
  FiberBundle.mem_baseSet_trivializationAt' a

/-- The actual local complex tangent frame normalized by the nonzero volume form. -/
@[expose] def tangentVolumeFrame (η : ComplexTwoForm M) (hη : ∀ x, η x ≠ 0)
    (a x : M) (hx : x ∈ tangentVolumeFrameDomain a) :
    TangentSpace I x ≃L[ℂ] (ℂ × ℂ) :=
  complexVolumeFrame (η x) (hη x)
    ((trivializationAt (ℂ × ℂ) (TangentSpace I) a).continuousLinearEquivAt ℂ x hx)

/-- The original two-form is standard area in every such actual tangent frame. -/
theorem tangentVolumeFrame_area (η : ComplexTwoForm M) (hη : ∀ x, η x ≠ 0)
    (a x : M) (hx : x ∈ tangentVolumeFrameDomain a) (v : Fin 2 → TangentSpace I x) :
    complexAreaAlternatingForm (tangentVolumeFrame η hη a x hx ∘ v) = η x v :=
  complexVolumeFrame_area (η x) (hη x) _ v

/-- Transition operators normalize the original complex tangent coordinate changes. -/
@[expose] def tangentVolumeTransition (η : ComplexTwoForm M) (a b x : M) :
    (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  bundleVolumeTransition η (trivializationAt (ℂ × ℂ) (TangentSpace I) a)
    (trivializationAt (ℂ × ℂ) (TangentSpace I) b) x

/-- The transition operator is exactly the composite of the two actual fibre frames. -/
theorem tangentVolumeTransition_eq (η : ComplexTwoForm M) (hη : ∀ x, η x ≠ 0)
    (a b x : M) (hx : x ∈ tangentVolumeFrameDomain a ∩ tangentVolumeFrameDomain b) :
    tangentVolumeTransition η a b x = ContinuousLinearEquiv.toContinuousLinearMap
      ((tangentVolumeFrame η hη a x hx.1).symm.trans (tangentVolumeFrame η hη b x hx.2)) :=
  bundleVolumeTransition_eq η hη _ _ x hx

/-- The normalized tangent transitions are continuous on the original open overlaps. -/
theorem continuousOn_tangentVolumeTransition (η : ComplexTwoForm M)
    (hη : η.IsHolomorphic) (hη0 : ∀ x, η x ≠ 0) (a b : M) :
    ContinuousOn (tangentVolumeTransition η a b)
      (tangentVolumeFrameDomain a ∩ tangentVolumeFrameDomain b) :=
  continuousOn_bundleVolumeTransition η hη0 hη.continuous _ _

/-- Actual tangent transition determinants equal one throughout each original overlap. -/
theorem tangentVolumeTransition_det (η : ComplexTwoForm M) (hη : ∀ x, η x ≠ 0)
    (a b x : M) (hx : x ∈ tangentVolumeFrameDomain a ∩ tangentVolumeFrameDomain b) :
    LinearMap.det (tangentVolumeTransition η a b x).toLinearMap = 1 :=
  bundleVolumeTransition_det η hη _ _ x hx

/-- The actual normalized tangent transitions satisfy the cocycle equation. -/
theorem tangentVolumeTransition_comp (η : ComplexTwoForm M) (hη : ∀ x, η x ≠ 0)
    (a b c x : M) (ha : x ∈ tangentVolumeFrameDomain a)
    (hb : x ∈ tangentVolumeFrameDomain b) (hc : x ∈ tangentVolumeFrameDomain c) :
    (tangentVolumeTransition η b c x).comp (tangentVolumeTransition η a b x) =
      tangentVolumeTransition η a c x :=
  bundleVolumeTransition_comp η hη _ _ _ x ha hb hc

end Smoothability
