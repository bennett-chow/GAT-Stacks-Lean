/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CompactlySupportedCohomology.Defs
public import Mathlib.Topology.Maps.Proper.Basic

/-! # Proper pullback on the original compactly supported integral cohomology

Each representative is pulled back to the actual compact inverse image of its
support. Compatibility is proved before passing to the direct limit.
-/

public section
noncomputable section

open TopologicalSpace Set DifferentialGeometry.Topology

namespace Smoothability

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The actual compact inverse image of a compact support under a proper map. -/
@[expose] def properCompactPreimage (f : C(X, Y)) (hf : IsProperMap f) (K : Compacts Y) :
    Compacts X := ⟨f ⁻¹' K, hf.isCompact_preimage K.isCompact⟩

/-- Pullback of one relative cohomology representative with its actual inverse-image support. -/
@[expose] def compactSupportProperRepresentative (n : ℕ) (f : C(X, Y)) (hf : IsProperMap f)
    (K : Compacts Y) :
    integralRelativeCohomology n (K : Set Y)ᶜ →ₗ[ℤ]
      integralCompactlySupportedCohomology n X :=
  (integralRelativeToCompactlySupportedCohomology n (properCompactPreimage f hf K)).comp
    (integralRelativeCohomologyMap n f (show MapsTo f
      (properCompactPreimage f hf K : Set X)ᶜ (K : Set Y)ᶜ from fun _ h => h))

/-- Pulling back representatives respects enlargement of compact support. -/
theorem compactSupportProperRepresentative_map (n : ℕ) (f : C(X, Y)) (hf : IsProperMap f)
    (K L : Compacts Y) (h : K ≤ L) (a : integralRelativeCohomology n (K : Set Y)ᶜ) :
    compactSupportProperRepresentative n f hf L
      (integralRelativeCohomologyMap n (ContinuousMap.id Y)
        (show MapsTo (ContinuousMap.id Y) (L : Set Y)ᶜ (K : Set Y)ᶜ from
          compl_subset_compl.mpr h) a) =
      compactSupportProperRepresentative n f hf K a := by
  let hKL : properCompactPreimage f hf K ≤ properCompactPreimage f hf L :=
    preimage_mono h
  have hn := integralRelativeToCompactlySupportedCohomology_map n
    (properCompactPreimage f hf K) (properCompactPreimage f hf L) hKL
    (integralRelativeCohomologyMap n f
      (show MapsTo f (properCompactPreimage f hf K : Set X)ᶜ (K : Set Y)ᶜ from
        fun _ hx => hx) a)
  unfold compactSupportProperRepresentative
  simp only [LinearMap.comp_apply]
  rw [← hn]
  congr 1
  change ((integralRelativeCohomologyMap n f _).comp
    (integralRelativeCohomologyMap n (ContinuousMap.id Y) _)) a =
      ((integralRelativeCohomologyMap n (ContinuousMap.id X) _).comp
        (integralRelativeCohomologyMap n f _)) a
  rw [← integralRelativeCohomologyMap_comp, ← integralRelativeCohomologyMap_comp]
  rfl

/-- Proper pullback on the original compactly supported integral cohomology. -/
@[expose] def integralCompactlySupportedCohomologyProperPullback (n : ℕ)
    (f : C(X, Y)) (hf : IsProperMap f) :
    integralCompactlySupportedCohomology n Y →ₗ[ℤ]
      integralCompactlySupportedCohomology n X :=
  integralCompactlySupportedCohomologyDesc n (compactSupportProperRepresentative n f hf)
    (compactSupportProperRepresentative_map n f hf)

/-- Proper pullback is the actual relative pullback on each compact representative. -/
theorem integralCompactlySupportedCohomologyProperPullback_representative (n : ℕ)
    (f : C(X, Y)) (hf : IsProperMap f) (K : Compacts Y)
    (a : integralRelativeCohomology n (K : Set Y)ᶜ) :
    integralCompactlySupportedCohomologyProperPullback n f hf
      (integralRelativeToCompactlySupportedCohomology n K a) =
        integralRelativeToCompactlySupportedCohomology n (properCompactPreimage f hf K)
          (integralRelativeCohomologyMap n f
            (show MapsTo f (properCompactPreimage f hf K : Set X)ᶜ (K : Set Y)ᶜ from
              fun _ hx => hx) a) :=
  integralCompactlySupportedCohomologyDesc_representative n _ _ K a

/-- A representative formula with a specified compact inverse-image support. -/
theorem integralCompactlySupportedCohomologyProperPullback_support (n : ℕ)
    (f : C(X, Y)) (hf : IsProperMap f) (K : Compacts Y) (L : Compacts X)
    (hL : (L : Set X) = f ⁻¹' (K : Set Y))
    (hm : MapsTo f (L : Set X)ᶜ (K : Set Y)ᶜ)
    (a : integralRelativeCohomology n (K : Set Y)ᶜ) :
    integralCompactlySupportedCohomologyProperPullback n f hf
      (integralRelativeToCompactlySupportedCohomology n K a) =
        integralRelativeToCompactlySupportedCohomology n L
          (integralRelativeCohomologyMap n f hm a) := by
  have he : L = properCompactPreimage f hf K := Compacts.ext hL
  subst L
  exact integralCompactlySupportedCohomologyProperPullback_representative n f hf K a

/-- Forgetting compact support commutes with actual proper pullback. -/
theorem integralCompactlySupportedCohomologyProperPullback_absolute (n : ℕ)
    (f : C(X, Y)) (hf : IsProperMap f) (a : integralCompactlySupportedCohomology n Y) :
    integralCompactlySupportedToSingularCohomology n X
      (integralCompactlySupportedCohomologyProperPullback n f hf a) =
    integralSingularCohomologyMap n f
      (integralCompactlySupportedToSingularCohomology n Y a) := by
  obtain ⟨K, b, rfl⟩ := integralCompactlySupportedCohomology_exists_representative n a
  rw [integralCompactlySupportedCohomologyProperPullback_representative,
    integralCompactlySupportedToSingularCohomology_representative,
    integralCompactlySupportedToSingularCohomology_representative]
  exact LinearMap.congr_fun (integralRelativeToAbsoluteCohomology_natural n f _) b

end Smoothability
