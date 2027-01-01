/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Topology.Frontier

/-! # Stable compact images of original Euclidean open embeddings

Compact separation keeps the inner image away from the perturbed outer
sphere. Connectedness then prevents the inner image from leaving the open
outer image. No surjectivity, inverse selection, invariance of domain, or
nonempty-sphere assumption is used. The original norm and topology are fixed.

This is the image-inclusion part of the compact-control argument in
J. M. Kister, *Microbundles are Fibre Bundles*, Annals of Mathematics (2) 80
(1964), Proposition 1, pp.191--192. The inspected primary source is
`work/ks-references/Kister1964Microbundles.pdf`, publicly available at
https://www.maths.gla.ac.uk/~mpowell/Kister%201964.pdf.
-/

public section

open Set Topology Metric

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The frontier of an open image of a ball lies in the image of its sphere.
Compactness of the ORIGINAL closed ball controls the closure of the image.
The codomain need only be Hausdorff; injectivity is not required here. -/
theorem frontier_image_ball_subset_image_sphere
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f : C(E, Y)) (hf : IsOpenMap f) (R : ℝ) :
    frontier (f '' ball (0 : E) R) ⊆ f '' sphere (0 : E) R := by
  have hclosure : closure (f '' ball (0 : E) R) ⊆ f '' closedBall (0 : E) R :=
    closure_minimal (image_mono ball_subset_closedBall)
      (((isCompact_closedBall (0 : E) R).image f.continuous).isClosed)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hclosure hy.1
  refine ⟨x, mem_sphere.mpr ?_, rfl⟩
  have hnot : ¬dist x (0 : E) < R := by
    intro hxlt
    apply hy.2
    rw [(hf _ isOpen_ball).interior_eq]
    exact ⟨x, mem_ball.mpr hxlt, rfl⟩
  exact le_antisymm (mem_closedBall.mp hx) (le_of_not_gt hnot)

/-- Uniform closeness on the outer sphere forces containment of the smaller
compact image. The comparison map only needs to be an open continuous map
agreeing at zero; the fixed map only needs to be continuous and injective.
The sphere may be empty, so the zero-dimensional model is included. -/
theorem exists_pos_image_closedBall_subset_image_ball_of_sphere_close
    (g : C(E, E)) (hg : Function.Injective g)
    (r R : ℝ) (hr : 0 ≤ r) (hrR : r < R) :
    ∃ δ > 0, ∀ h : C(E, E), IsOpenMap h → h 0 = g 0 →
      (∀ x ∈ sphere (0 : E) R, dist (h x) (g x) < δ) →
      g '' closedBall (0 : E) r ⊆ h '' ball (0 : E) R := by
  let K : Set E := g '' closedBall (0 : E) r
  let L : Set E := g '' sphere (0 : E) R
  have hK : IsCompact K := (isCompact_closedBall (0 : E) r).image g.continuous
  have hL : IsCompact L := (isCompact_sphere (0 : E) R).image g.continuous
  have hdisjoint : Disjoint K L := by
    apply disjoint_left.mpr
    rintro z ⟨x, hx, hgx⟩ ⟨y, hy, hgy⟩
    have hxy : x = y := hg (hgx.trans hgy.symm)
    have hxlt : dist x (0 : E) < R := lt_of_le_of_lt (mem_closedBall.mp hx) hrR
    have hxeq : dist x (0 : E) = R := hxy.symm ▸ mem_sphere.mp hy
    exact (ne_of_lt hxlt) hxeq
  obtain ⟨δ, hδ, hseparated⟩ := hdisjoint.exists_thickenings hK hL.isClosed
  refine ⟨δ, hδ, ?_⟩
  intro h hopen hzero hclose z hz
  by_contra hzout
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  have hconnected : IsPreconnected K :=
    (isPreconnected_closedBall (x := (0 : E)) (r := r)).image g g.continuous.continuousOn
  have hmeets : (K ∩ h '' ball (0 : E) R).Nonempty :=
    ⟨g 0, ⟨0, mem_closedBall_self hr, rfl⟩, ⟨0, mem_ball_self hR, hzero⟩⟩
  obtain ⟨w, hwK, hwfrontier⟩ :=
    hconnected.inter_frontier_nonempty hmeets ⟨z, hz, hzout⟩
  obtain ⟨x, hx, hhx⟩ := frontier_image_ball_subset_image_sphere h hopen R hwfrontier
  have hwL : w ∈ thickening δ L := by
    apply mem_thickening_iff.mpr
    refine ⟨g x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← hhx]
    exact hclose x hx
  exact disjoint_left.mp hseparated (self_subset_thickening hδ K hwK) hwL

/-- Image stability for actual origin-fixing open embeddings of the same
finite-dimensional real normed model, using uniform closeness on the original
outer closed ball. Radius zero and the zero-dimensional model are allowed. -/
theorem exists_pos_image_closedBall_subset_image_ball
    (g : C(E, E)) (hg : IsOpenEmbedding g) (hgzero : g 0 = 0)
    (r R : ℝ) (hr : 0 ≤ r) (hrR : r < R) :
    ∃ δ > 0, ∀ h : C(E, E), IsOpenEmbedding h → h 0 = 0 →
      (∀ x ∈ closedBall (0 : E) R, dist (h x) (g x) < δ) →
      g '' closedBall (0 : E) r ⊆ h '' ball (0 : E) R := by
  obtain ⟨δ, hδ, hstable⟩ :=
    exists_pos_image_closedBall_subset_image_ball_of_sphere_close g hg.injective r R hr hrR
  refine ⟨δ, hδ, ?_⟩
  intro h hh hhzero hclose
  exact hstable h hh.isOpenMap (hhzero.trans hgzero.symm)
    (fun x hx => hclose x (sphere_subset_closedBall hx))

end Smoothability
