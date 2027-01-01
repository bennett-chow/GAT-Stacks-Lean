/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact

/-! # Quantitative inverse-coordinate control on compact sets

For a continuous injective map, compact pairs at least `ε` apart have a
positive lower bound on their image distance. Small image distance therefore
forces small original distance, on two independently specified compact sets.
The final corollary applies this to an equal-image equation for a perturbation.

This is the compact inverse-coordinate ingredient in the proof of Proposition 1
of J. M. Kister, *Microbundles are Fibre Bundles*, Annals of Mathematics (2),
80 (1964), pp. 191–192. Consulted source: `work/ks-references/Kister1964Microbundles.pdf`,
https://www.maths.gla.ac.uk/~mpowell/Kister%201964.pdf.
The proof uses only compactness and metric separation.
It introduces no inverse outside the image and no nonemptiness or dimension
assumption. Empty sets of separated pairs are handled by the compact lower
bound theorem itself.
-/

public section

open Set

namespace Smoothability

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- On two compact subsets, pairs separated by a positive original distance
have a uniformly positive image distance under a continuous injective map. -/
theorem exists_pos_le_image_dist_of_compact
    {K L : Set X} (hK : IsCompact K) (hL : IsCompact L)
    (g : X → Y) (hg : Continuous g) (hinj : Function.Injective g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∀ y ∈ L, ε ≤ dist x y → δ ≤ dist (g x) (g y) := by
  let S : Set (X × X) := (K ×ˢ L) ∩ {z | ε ≤ dist z.1 z.2}
  have hS : IsCompact S :=
    (hK.prod hL).inter_right (isClosed_le continuous_const continuous_dist)
  have hc : Continuous fun z : X × X => dist (g z.1) (g z.2) :=
    (hg.comp continuous_fst).dist (hg.comp continuous_snd)
  have hpos : ∀ z ∈ S, 0 < dist (g z.1) (g z.2) := by
    intro z hz
    apply dist_pos.mpr
    intro heq
    have hxy := hinj heq
    have hdist : ε ≤ dist z.1 z.2 := hz.2
    have hbad : ε ≤ 0 := by simpa only [hxy, dist_self] using hdist
    exact (not_le_of_gt hε) hbad
  obtain ⟨δ, hδ, hbound⟩ := hS.exists_forall_le' hc.continuousOn hpos
  exact ⟨δ, hδ, fun x hx y hy hxy => hbound (x, y) ⟨⟨hx, hy⟩, hxy⟩⟩

/-- On two compact subsets, sufficiently close image points have close original
coordinates. No inverse map or surjectivity premise is needed. -/
theorem exists_pos_image_dist_lt_imp_dist_lt_of_compact
    {K L : Set X} (hK : IsCompact K) (hL : IsCompact L)
    (g : X → Y) (hg : Continuous g) (hinj : Function.Injective g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∀ y ∈ L, dist (g x) (g y) < δ → dist x y < ε := by
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_le_image_dist_of_compact hK hL g hg hinj hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hclose
  by_contra hfar
  exact (not_lt_of_ge (hbound x hx y hy (le_of_not_gt hfar))) hclose

/-- A uniformly small perturbation on the second compact set has controlled
inverse coordinates whenever its image actually equals an original image.
The perturbation needs no continuity or injectivity for this implication. -/
theorem exists_pos_perturbation_eq_image_imp_dist_lt_of_compact
    {K L : Set X} (hK : IsCompact K) (hL : IsCompact L)
    (g : X → Y) (hg : Continuous g) (hinj : Function.Injective g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ h : X → Y, (∀ y ∈ L, dist (h y) (g y) < δ) →
        ∀ x ∈ K, ∀ y ∈ L, h y = g x → dist y x < ε := by
  obtain ⟨δ, hδ, hcontrol⟩ :=
    exists_pos_image_dist_lt_imp_dist_lt_of_compact hK hL g hg hinj hε
  refine ⟨δ, hδ, ?_⟩
  intro h hclose x hx y hy heq
  have himage : dist (g x) (g y) < δ := by
    rw [← heq]
    exact hclose y hy
  simpa only [dist_comm] using hcontrol x hx y hy himage

end Smoothability
