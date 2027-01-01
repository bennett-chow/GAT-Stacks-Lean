/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ProductMicrobundle
public import Smoothability.Topology.MicrobundleNeighborhoodEquiv
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Microbundles with a subsingleton model

For a subsingleton model with its selected zero, every point in an original
chart source is an original section point. Consequently the section of a
genuine microbundle is an open embedding. Its range, with the original
subspace topology, is homeomorphic to the original base with inverse given
by the original projection.

The actual range is also a section neighborhood equivalent to the original
trivial product with this same model. The neighborhood representative has
source exactly the original section range and target the full product.
This is the zero-dimensional case only; no positive-rank Kister--Mazur or
stable classification assertion is made.
-/

public section
noncomputable section

open Set Filter TopologicalSpace Topology

namespace Smoothability

namespace TopologicalMicrobundleChart

variable {F B X : Type*} [TopologicalSpace F] [Zero F] [Subsingleton F]
  [TopologicalSpace B] [TopologicalSpace X]
  {i : C(B, X)} {p : C(X, B)} (c : TopologicalMicrobundleChart F i p)

/-- In a subsingleton model, the original chart inverse at zero recovers every
point of the original chart source from its original projection. -/
theorem section_projection_of_mem_source (x : X) (hx : x ∈ c.chart.source) :
    i (p x) = x := by
  have hb : p x ∈ c.baseSet := c.projection_mem_baseSet ⟨x, hx⟩
  have hcoord : c.chart x = (p x, (0 : F)) :=
    Prod.ext (c.chart_fst x hx) (Subsingleton.elim _ _)
  have hinv := congrArg c.chart.symm hcoord
  rw [c.chart.left_inv hx] at hinv
  have hzero : c.chart.symm (p x, (0 : F)) = i (p x) :=
    c.homeomorph_symm_zero ⟨p x, hb⟩
  exact (hinv.trans hzero).symm

/-- The actual chart source is exactly the image of its base under the SAME
original section, not merely an abstract copy of that base. -/
theorem source_eq_section_image :
    c.chart.source = i '' (c.baseSet : Set B) := by
  ext x
  constructor
  · intro hx
    exact ⟨p x, c.projection_mem_baseSet ⟨x, hx⟩,
      c.section_projection_of_mem_source x hx⟩
  · rintro ⟨b, hb, rfl⟩
    exact c.section_mem_source b hb

end TopologicalMicrobundleChart

namespace IsTopologicalMicrobundle

variable {F B X : Type*} [TopologicalSpace F] [Zero F]
  [TopologicalSpace B] [TopologicalSpace X]
  {i : C(B, X)} {p : C(X, B)} (h : IsTopologicalMicrobundle F i p)

include h

/-- The original section is an embedding because the original continuous
projection is its left inverse. This fact does not require a subsingleton model. -/
theorem isEmbedding_section : IsEmbedding i :=
  (show Function.LeftInverse p i from h.projection_section).isEmbedding
    p.continuous i.continuous

/-- The original base is homeomorphic to its actual section range, with the
original subspace topology. This reuses the existing embedding-range API. -/
@[expose] def sectionRangeHomeomorph : B ≃ₜ range i :=
  h.isEmbedding_section.toHomeomorph

/-- The range homeomorphism is exactly the original section. -/
theorem sectionRangeHomeomorph_apply_val (b : B) :
    (h.sectionRangeHomeomorph b).val = i b := rfl

/-- Its inverse is exactly the original projection restricted to the range. -/
theorem sectionRangeHomeomorph_symm_apply (x : range i) :
    h.sectionRangeHomeomorph.symm x = p x.val := by
  have hx := congrArg (fun y : range i => p y.val)
    (h.sectionRangeHomeomorph.apply_symm_apply x)
  change p (i (h.sectionRangeHomeomorph.symm x)) = p x.val at hx
  exact (h.projection_section _).symm.trans hx

variable [Subsingleton F]

/-- Each section point has an original open chart source consisting entirely
of section points, so the entire original section range is open. -/
theorem isOpen_range_section_of_subsingleton : IsOpen (range i) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨b, rfl⟩
  obtain ⟨c, hb⟩ := h.locally_trivial b
  apply Filter.mem_of_superset
    (c.chart.open_source.mem_nhds (c.section_mem_source b hb))
  intro x hx
  exact ⟨p x, c.section_projection_of_mem_source x hx⟩

/-- The original section is an open embedding for a subsingleton model. -/
theorem isOpenEmbedding_section_of_subsingleton : IsOpenEmbedding i :=
  ⟨h.isEmbedding_section, h.isOpen_range_section_of_subsingleton⟩

/-- The exact original section range as an open neighborhood in the total space. -/
@[expose] def sectionRangeOpen : Opens X :=
  ⟨range i, h.isOpen_range_section_of_subsingleton⟩

/-- The actual section neighborhood is homeomorphic to the original trivial
product, using the original projection and the unique model vector. -/
@[expose] def sectionProductHomeomorph : h.sectionRangeOpen ≃ₜ B × F := by
  let : Unique F := { default := 0, uniq := fun v => Subsingleton.elim v 0 }
  exact h.sectionRangeHomeomorph.symm.trans (Homeomorph.prodUnique B F).symm

/-- Coordinates on the section neighborhood use the original projection. -/
theorem sectionProductHomeomorph_apply (x : h.sectionRangeOpen) :
    h.sectionProductHomeomorph x = (p x.val, (0 : F)) := by
  exact congrArg (fun b : B => (b, (0 : F)))
    (h.sectionRangeHomeomorph_symm_apply ⟨x.val, x.property⟩)

/-- The inverse product coordinates use the original section at the specified base. -/
theorem sectionProductHomeomorph_symm_apply_val (b : B) (v : F) :
    (h.sectionProductHomeomorph.symm (b, v)).val = i b := rfl

/-- The actual product coordinates send the original section to zero. -/
theorem sectionProductHomeomorph_section (b : B) :
    h.sectionProductHomeomorph ⟨i b, ⟨b, rfl⟩⟩ = (b, (0 : F)) := by
  rw [h.sectionProductHomeomorph_apply, h.projection_section]

/-- The first coordinate is precisely the original projection. -/
theorem sectionProductHomeomorph_projection (x : h.sectionRangeOpen) :
    (h.sectionProductHomeomorph x).1 = p x.val :=
  congrArg Prod.fst (h.sectionProductHomeomorph_apply x)

/-- A genuine neighborhood equivalence to the original trivial product.
Its source is the exact original section range; its target is the full product. -/
@[expose] def sectionNeighborhoodEquivProduct :
    SectionNeighborhoodEquiv i p (productZeroSectionMap B F) (productProjectionMap B F) :=
  SectionNeighborhoodEquiv.ofHomeomorph h.sectionRangeOpen ⊤
    (h.sectionProductHomeomorph.trans (Homeomorph.Set.univ (B × F)).symm)
    (fun b => ⟨b, rfl⟩) (fun _ => trivial)
    (h.sectionProductHomeomorph_section) (h.sectionProductHomeomorph_projection)

/-- No extra points outside the original section range enter the source. -/
theorem sectionNeighborhoodEquivProduct_source :
    h.sectionNeighborhoodEquivProduct.chart.source = range i := rfl

/-- Every actual product point is in the target. -/
theorem sectionNeighborhoodEquivProduct_target :
    h.sectionNeighborhoodEquivProduct.chart.target = univ := rfl

/-- On its actual source the representative is the original projection paired with zero. -/
theorem sectionNeighborhoodEquivProduct_apply (x : X) (hx : x ∈ range i) :
    h.sectionNeighborhoodEquivProduct.chart x = (p x, (0 : F)) := by
  exact (SectionNeighborhoodEquiv.ofHomeomorph_apply
    (iX := i) (pX := p) (iY := productZeroSectionMap B F) (pY := productProjectionMap B F)
    h.sectionRangeOpen ⊤
    (h.sectionProductHomeomorph.trans (Homeomorph.Set.univ (B × F)).symm)
    (fun b => ⟨b, rfl⟩) (fun _ => trivial)
    (h.sectionProductHomeomorph_section) (h.sectionProductHomeomorph_projection) x hx).trans
      (h.sectionProductHomeomorph_apply ⟨x, hx⟩)

/-- The inverse on the full actual product is the SAME original section. -/
theorem sectionNeighborhoodEquivProduct_symm_apply (b : B) (v : F) :
    h.sectionNeighborhoodEquivProduct.chart.symm (b, v) = i b := by
  have hv : v = (0 : F) := Subsingleton.elim _ _
  rw [hv]
  exact h.sectionNeighborhoodEquivProduct.symm_map_section b

end IsTopologicalMicrobundle

end Smoothability
