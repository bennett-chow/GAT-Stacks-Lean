/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Connected.Basic

/-! # Transferring the closed fiber of the generic-point closure

Base change the ambient scheme Y to the local ring at x. The projection
back to Y is a preimmersion, hence an embedding of topological spaces.
It suffices to produce a proper map to this local ambient scheme which
hits the generic point of the embedded source. No isomorphism of the
two projective presentations is needed.
-/

open AlgebraicGeometry CategoryTheory Limits Set

namespace MMPCheck

/-- Under a proper map followed by an embedding the closure of one point
covers all of its specializations that are in the embedding's image. -/
theorem generic_fiber_transfer {M Y X Z : Scheme.{0}}
    (j : M ⟶ Y) [IsClosedImmersion j] (r : Y ⟶ X) (p : M ⟶ X) (hp : j ≫ r = p)
    (η : M) (hη : closure ({η} : Set M) = univ) (x : X)
    (s : Z ⟶ pullback r (X.fromSpecStalk x)) [IsProper s]
    (z : Z) (hz : pullback.fst r (X.fromSpecStalk x) (s z) = j η)
    (hc : _root_.IsPreconnected
      (closure ({z} : Set Z) ∩ ((s ≫ pullback.snd r (X.fromSpecStalk x)) ⁻¹'
        {IsLocalRing.closedPoint (X.presheaf.stalk x)}))) :
    _root_.IsPreconnected (p ⁻¹' {x}) := by
  let b := X.fromSpecStalk x
  let c := IsLocalRing.closedPoint (X.presheaf.stalk x)
  let π := pullback.fst r b
  let ρ := pullback.snd r b
  have closed : b c = x := Scheme.fromSpecStalk_closedPoint
  have sq (t : ↑(pullback r b)) : r (π t) = b (ρ t) := by
    change (pullback.fst r b ≫ r) t = (pullback.snd r b ≫ b) t
    rw [pullback.condition]
  have hJ : closure ({j η} : Set Y) = range j := by
    rw [← image_singleton, j.isClosedEmbedding.closure_image_eq, hη, image_univ]
  have image : s '' closure ({z} : Set Z) = π ⁻¹' range j := by
    rw [← s.isClosedMap.closure_image_eq_of_continuous s.continuous, image_singleton,
      π.isEmbedding.closure_eq_preimage_closure_image, image_singleton]
    change π ⁻¹' closure ({pullback.fst r (X.fromSpecStalk x) (s z)} : Set Y) = _
    rw [hz, hJ]
  let F : Set Z := closure {z} ∩ (s ≫ ρ) ⁻¹' {c}
  have eq : (π ∘ s) '' F = j '' (p ⁻¹' {x}) := by
    ext t
    constructor
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      have h : s w ∈ π ⁻¹' range j := image ▸ mem_image_of_mem s hw
      obtain ⟨m, hm⟩ := h
      refine ⟨m, ?_, hm⟩
      change p m = x
      rw [← hp, Scheme.Hom.comp_apply, hm, sq, show ρ (s w) = c from hw', closed]
    · rintro ⟨m, hm, rfl⟩
      have e : r (j m) = b c := by
        rw [closed, ← Scheme.Hom.comp_apply, hp]
        exact hm
      obtain ⟨a, ha, ha'⟩ :=
        Scheme.Pullback.exists_preimage_pullback (f := r) (g := b) (j m) c e
      have h : a ∈ s '' closure ({z} : Set Z) := by
        rw [image]
        exact ⟨m, ha.symm⟩
      obtain ⟨w, hw, rfl⟩ := h
      exact ⟨w, ⟨hw, ha'⟩, ha⟩
  apply j.isClosedEmbedding.isEmbedding.isInducing.isPreconnected_image.mp
  rw [← eq]
  exact hc.image _ (π.continuous.comp s.continuous).continuousOn

end MMPCheck
