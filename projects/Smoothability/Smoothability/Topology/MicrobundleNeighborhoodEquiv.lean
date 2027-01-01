/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TopologicalMicrobundle
public import Smoothability.Topology.DiagonalNeighborhood

/-! # Equivalences on actual neighborhoods of fixed sections

A section-neighborhood equivalence is a representative of a microbundle germ
equivalence: it is an actual open partial homeomorphism over the fixed base,
with source and target containing every original section point. It exposes the
homeomorphism between those actual neighborhoods. No quotient of representatives
or stable microbundle classification is asserted.

Composition restricts the source and target to the actual compatible intersections.
The smooth tangent witness reuses the accepted diagonal-neighborhood homeomorphism
on the original tangent bundle. It does not reconstruct an exponential map.
Reference: Friedl--Nagel--Orson--Powell, *A survey of the foundations of
four-manifold theory in the topological category*, section 6.2, Definition 6.15
and its neighborhood-equivalence discussion (p. 48), and Definition 6.18 (p. 49).
The consulted source is `work/ks-references/GuideTopMfd.pdf`, from
https://www.maths.gla.ac.uk/~mpowell/GuideTopMfd.pdf.

-/

public section
noncomputable section

open Bundle Manifold Set TopologicalSpace Topology
open scoped Manifold ContDiff

namespace Smoothability

section Neighborhoods

variable {B X Y Z : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]

/-- An actual equivalence near every point of two fixed sections, over their
fixed original projection maps. Source and target carry their original topologies. -/
structure SectionNeighborhoodEquiv (iX : C(B, X)) (pX : C(X, B))
    (iY : C(B, Y)) (pY : C(Y, B)) where
  /-- The actual local homeomorphism on the original total spaces. -/
  chart : OpenPartialHomeomorph X Y
  /-- The source contains the whole original source section. -/
  source_section : ∀ b, iX b ∈ chart.source
  /-- The target contains the whole original target section. -/
  target_section : ∀ b, iY b ∈ chart.target
  /-- The given source section maps to the given target section. -/
  map_section : ∀ b, chart (iX b) = iY b
  /-- The given projection is preserved on the actual source neighborhood. -/
  map_projection : ∀ x ∈ chart.source, pY (chart x) = pX x

namespace SectionNeighborhoodEquiv

variable {iX : C(B, X)} {pX : C(X, B)} {iY : C(B, Y)} {pY : C(Y, B)}
  {iZ : C(B, Z)} {pZ : C(Z, B)}
  (e : SectionNeighborhoodEquiv iX pX iY pY)

/-- The actual open source neighborhood of the entire fixed section. -/
@[expose] def source : Opens X := ⟨e.chart.source, e.chart.open_source⟩

/-- The actual open target neighborhood of the entire fixed section. -/
@[expose] def target : Opens Y := ⟨e.chart.target, e.chart.open_target⟩

/-- The genuine homeomorphism between the two section neighborhoods. -/
@[expose] def homeomorph : e.source ≃ₜ e.target := e.chart.toHomeomorphSourceTarget

/-- This neighborhood homeomorphism is exactly the original map on its source. -/
theorem homeomorph_apply (x : e.source) : (e.homeomorph x).val = e.chart x.val := rfl

/-- The genuine neighborhood homeomorphism preserves the original section. -/
theorem homeomorph_section (b : B) :
    e.homeomorph ⟨iX b, e.source_section b⟩ = ⟨iY b, e.target_section b⟩ := by
  apply Subtype.ext
  exact e.map_section b

/-- The genuine neighborhood homeomorphism preserves the original projection. -/
theorem homeomorph_projection (x : e.source) : pY (e.homeomorph x).val = pX x.val :=
  e.map_projection x.val x.property

/-- The inverse map preserves the fixed sections. -/
theorem symm_map_section (b : B) : e.chart.symm (iY b) = iX b := by
  have h := congrArg e.chart.symm (e.map_section b)
  rw [e.chart.left_inv (e.source_section b)] at h
  exact h.symm

/-- The inverse map preserves the original projection on its actual domain. -/
theorem symm_map_projection (y : Y) (hy : y ∈ e.chart.target) :
    pX (e.chart.symm y) = pY y := by
  have h := e.map_projection (e.chart.symm y) (e.chart.map_target hy)
  rw [e.chart.right_inv hy] at h
  exact h.symm

/-- The identity on the original total space is a section-neighborhood equivalence. -/
@[expose] def refl (i : C(B, X)) (p : C(X, B)) : SectionNeighborhoodEquiv i p i p where
  chart := OpenPartialHomeomorph.refl X
  source_section := fun _ => trivial
  target_section := fun _ => trivial
  map_section := fun _ => rfl
  map_projection := fun _ _ => rfl

/-- Invert the actual neighborhood homeomorphism, retaining the fixed original maps. -/
@[expose] def symm : SectionNeighborhoodEquiv iY pY iX pX where
  chart := e.chart.symm
  source_section := e.target_section
  target_section := e.source_section
  map_section := e.symm_map_section
  map_projection := e.symm_map_projection

/-- Compose on the actual compatible neighborhoods. No map is assumed defined
on the entire original total space as a homeomorphism. -/
@[expose] def trans (f : SectionNeighborhoodEquiv iY pY iZ pZ) :
    SectionNeighborhoodEquiv iX pX iZ pZ where
  chart := e.chart.trans f.chart
  source_section := by
    intro b
    change iX b ∈ e.chart.source ∧ e.chart (iX b) ∈ f.chart.source
    refine ⟨e.source_section b, ?_⟩
    rw [e.map_section b]
    exact f.source_section b
  target_section := by
    intro b
    change iZ b ∈ f.chart.target ∧ f.chart.symm (iZ b) ∈ e.chart.target
    refine ⟨f.target_section b, ?_⟩
    rw [f.symm_map_section b]
    exact e.target_section b
  map_section := by
    intro b
    change f.chart (e.chart (iX b)) = iZ b
    rw [e.map_section b, f.map_section b]
  map_projection := by
    intro x hx
    change x ∈ e.chart.source ∧ e.chart x ∈ f.chart.source at hx
    exact (f.map_projection (e.chart x) hx.2).trans (e.map_projection x hx.1)

/-- Composition uses precisely the source intersection required by the two original maps. -/
theorem trans_source (f : SectionNeighborhoodEquiv iY pY iZ pZ) :
    ((e.trans f).source : Set X) =
      (e.source : Set X) ∩ e.chart ⁻¹' (f.source : Set Y) := rfl

/-- The composed target is precisely the corresponding inverse-image intersection. -/
theorem trans_target (f : SectionNeighborhoodEquiv iY pY iZ pZ) :
    ((e.trans f).target : Set Z) =
      (f.target : Set Z) ∩ f.chart.symm ⁻¹' (e.target : Set Y) := rfl

/-- On its actual source, composition is ordinary composition of the original maps. -/
theorem trans_apply (f : SectionNeighborhoodEquiv iY pY iZ pZ) (x : X) :
    (e.trans f).chart x = f.chart (e.chart x) := rfl

/-- Build a neighborhood-equivalence representative from a genuine homeomorphism
between open section neighborhoods. The fixed sections and projections supply
irrelevant outside-neighborhood values, so no nonempty-space assumption is needed. -/
@[expose] def ofHomeomorph (U : Opens X) (V : Opens Y) (h : U ≃ₜ V)
    (hU : ∀ b, iX b ∈ U) (hV : ∀ b, iY b ∈ V)
    (hi : ∀ b, (h ⟨iX b, hU b⟩).val = iY b)
    (hp : ∀ x : U, pY (h x).val = pX x.val) :
    SectionNeighborhoodEquiv iX pX iY pY := by
  classical
  let f : X → Y := fun x => if hx : x ∈ U then (h ⟨x, hx⟩).val else iY (pX x)
  let g : Y → X := fun y => if hy : y ∈ V then (h.symm ⟨y, hy⟩).val else iX (pY y)
  have hf (x : X) (hx : x ∈ U) : f x = (h ⟨x, hx⟩).val := by
    dsimp [f]
    rw [dite_eq_left hx]
  have hg (y : Y) (hy : y ∈ V) : g y = (h.symm ⟨y, hy⟩).val := by
    dsimp [g]
    rw [dite_eq_left hy]
  let c : OpenPartialHomeomorph X Y :=
    { toFun := f
      invFun := g
      source := U
      target := V
      map_source' := fun x hx => (hf x hx).symm ▸ (h ⟨x, hx⟩).property
      map_target' := fun y hy => (hg y hy).symm ▸ (h.symm ⟨y, hy⟩).property
      left_inv' := by
        intro x hx
        rw [hf x hx, hg _ (h ⟨x, hx⟩).property]
        exact congrArg Subtype.val (h.symm_apply_apply ⟨x, hx⟩)
      right_inv' := by
        intro y hy
        rw [hg y hy, hf _ (h.symm ⟨y, hy⟩).property]
        exact congrArg Subtype.val (h.apply_symm_apply ⟨y, hy⟩)
      open_source := U.isOpen
      open_target := V.isOpen
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (U : Set X).domRestrict f = fun x : U => (h x).val := by
          funext x
          exact hf x.val x.property
        rw [heq]
        exact continuous_subtype_val.comp h.continuous
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (V : Set Y).domRestrict g = fun y : V => (h.symm y).val := by
          funext y
          exact hg y.val y.property
        rw [heq]
        exact continuous_subtype_val.comp h.symm.continuous }
  refine ⟨c, hU, hV, ?_, ?_⟩
  · intro b
    exact (hf (iX b) (hU b)).trans (hi b)
  · intro x hx
    change pY (f x) = pX x
    rw [hf x hx]
    exact hp ⟨x, hx⟩

/-- The constructor retains the supplied homeomorphism on its actual open source. -/
theorem ofHomeomorph_apply (U : Opens X) (V : Opens Y) (h : U ≃ₜ V)
    (hU : ∀ b, iX b ∈ U) (hV : ∀ b, iY b ∈ V)
    (hi : ∀ b, (h ⟨iX b, hU b⟩).val = iY b)
    (hp : ∀ x : U, pY (h x).val = pX x.val) (x : X) (hx : x ∈ U) :
    (ofHomeomorph U V h hU hV hi hp).chart x = (h ⟨x, hx⟩).val := by
  dsimp [ofHomeomorph]
  rw [dite_eq_left hx]

end SectionNeighborhoodEquiv
end Neighborhoods

section SmoothTangent

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The continuous original zero section of the actual tangent bundle. -/
@[expose] def tangentZeroSectionMap : C(M, TangentBundle I M) :=
  ⟨zeroSection F (TangentSpace I), Bundle.Trivialization.continuous_zeroSection ℝ⟩

/-- The continuous original projection of the actual tangent bundle. -/
@[expose] def tangentProjectionMap : C(TangentBundle I M, M) :=
  ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F (TangentSpace I : M → Type _)⟩

/-- The accepted original tangent-to-diagonal homeomorphism gives an actual
section-neighborhood equivalence over the original base. Its tangent source is
the whole original tangent bundle; no metric or exponential-map choice is a premise. -/
@[expose] def tangentDiagonalNeighborhoodEquiv :
    SectionNeighborhoodEquiv (tangentZeroSectionMap I M) (tangentProjectionMap I M)
      (topologicalDiagonalSection (M := M)) (topologicalDiagonalProjection (M := M)) :=
  SectionNeighborhoodEquiv.ofHomeomorph
    (⊤ : Opens (TangentBundle I M)) (diagonalNeighborhood I M)
    ((Homeomorph.Set.univ (TangentBundle I M)).trans (diagonalNeighborhoodHomeomorph I M))
    (fun _ => trivial)
    (fun x => diagonal_subset_diagonalNeighborhood I M (show (x, x) ∈ diagonal M from rfl))
    (fun x => diagonalNeighborhoodHomeomorph_zeroSection I M x)
    (fun v => diagonalNeighborhoodHomeomorph_fst I M v.val)

/-- The tangent side of this actual neighborhood equivalence is the whole tangent bundle. -/
theorem tangentDiagonalNeighborhoodEquiv_source :
    ((tangentDiagonalNeighborhoodEquiv I M).source : Set (TangentBundle I M)) = univ := rfl

/-- Its target is exactly the previously constructed original diagonal neighborhood. -/
theorem tangentDiagonalNeighborhoodEquiv_target :
    ((tangentDiagonalNeighborhoodEquiv I M).target : Set (M × M)) =
      (diagonalNeighborhood I M : Set (M × M)) := rfl

/-- The actual forward map is the accepted tangent-to-diagonal map, on every tangent vector. -/
theorem tangentDiagonalNeighborhoodEquiv_apply (v : TangentBundle I M) :
    (tangentDiagonalNeighborhoodEquiv I M).chart v =
      (diagonalNeighborhoodHomeomorph I M v).val := by
  exact SectionNeighborhoodEquiv.ofHomeomorph_apply
    (iX := tangentZeroSectionMap I M) (pX := tangentProjectionMap I M)
    (iY := topologicalDiagonalSection) (pY := topologicalDiagonalProjection)
    (⊤ : Opens (TangentBundle I M)) (diagonalNeighborhood I M)
    ((Homeomorph.Set.univ (TangentBundle I M)).trans (diagonalNeighborhoodHomeomorph I M))
    (fun _ => trivial)
    (fun x => diagonal_subset_diagonalNeighborhood I M (show (x, x) ∈ diagonal M from rfl))
    (fun x => diagonalNeighborhoodHomeomorph_zeroSection I M x)
    (fun w => diagonalNeighborhoodHomeomorph_fst I M w.val) v (mem_univ v)

/-- The original zero section is identified with the original diagonal. -/
theorem tangentDiagonalNeighborhoodEquiv_zeroSection (x : M) :
    (tangentDiagonalNeighborhoodEquiv I M).chart (zeroSection F (TangentSpace I) x) =
      (x, x) :=
  (tangentDiagonalNeighborhoodEquiv I M).map_section x

/-- The original base projection agrees with the first projection throughout the tangent space. -/
theorem tangentDiagonalNeighborhoodEquiv_fst (v : TangentBundle I M) :
    ((tangentDiagonalNeighborhoodEquiv I M).chart v).1 = v.proj :=
  (tangentDiagonalNeighborhoodEquiv I M).map_projection v (mem_univ v)

end SmoothTangent
end Smoothability
