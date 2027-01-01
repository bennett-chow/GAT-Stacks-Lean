/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SectionNeighborhoodGermQuotient
public import Smoothability.Topology.MicrobundleStabilization
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Stabilization of actual section-neighborhood equivalences and germs

Take the product of the original partial homeomorphism with the identity on
a pointed topological space. Both original neighborhoods are multiplied by
the whole new factor. Agreement near the stabilized section is equivalent
to original germ agreement: one implication uses a product neighborhood,
and the other pulls the neighborhood back along the literal zero slice.

Identity, inverse, and composition are retained, and the existing germ
quotient inherits an injective stabilization map. This is an operation on
actual representatives and germs, not a stable reduction classification,
a comparison of classifying spaces, or a Kirby--Siebenmann theorem.

Reference: Kirby--Siebenmann, *Foundational Essays* (1977), Essay IV,
section 9, printed pp.190--192: stabilization by a trivial summand and its
compatibility with reductions. Only the elementary product operation is
constructed here, not the subsequent classification assertion.
-/

public section
noncomputable section

open Set TopologicalSpace Topology

namespace Smoothability

open MicrobundleStabilization

variable {B X Y Z : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]
  {iX : C(B, X)} {pX : C(X, B)} {iY : C(B, Y)} {pY : C(Y, B)}
  {iZ : C(B, Z)} {pZ : C(Z, B)}

namespace SectionNeighborhoodEquiv

/-- Stabilize the actual original neighborhood equivalence by the identity
on the original pointed factor. No norm, compactness, or projection-section
identity is required for this representative operation. -/
@[expose] def stabilize (e : SectionNeighborhoodEquiv iX pX iY pY)
    (V : Type*) [TopologicalSpace V] [Zero V] :
    SectionNeighborhoodEquiv (sectionMap V iX) (projectionMap V pX)
      (sectionMap V iY) (projectionMap V pY) where
  chart := e.chart.prod (OpenPartialHomeomorph.refl V)
  source_section := fun b => ⟨e.source_section b, mem_univ _⟩
  target_section := fun b => ⟨e.target_section b, mem_univ _⟩
  map_section := fun b => Prod.ext (e.map_section b) rfl
  map_projection := fun z hz => e.map_projection z.1 hz.1

/-- The original source is multiplied by the entire pointed factor. -/
theorem stabilize_source (e : SectionNeighborhoodEquiv iX pX iY pY)
    (V : Type*) [TopologicalSpace V] [Zero V] :
    (e.stabilize V).chart.source = e.chart.source ×ˢ (univ : Set V) := rfl

/-- The original target is multiplied by the entire pointed factor. -/
theorem stabilize_target (e : SectionNeighborhoodEquiv iX pX iY pY)
    (V : Type*) [TopologicalSpace V] [Zero V] :
    (e.stabilize V).chart.target = e.chart.target ×ˢ (univ : Set V) := rfl

/-- The stabilized forward map retains both original coordinates exactly. -/
theorem stabilize_apply (e : SectionNeighborhoodEquiv iX pX iY pY)
    (V : Type*) [TopologicalSpace V] [Zero V] (z : X × V) :
    (e.stabilize V).chart z = (e.chart z.1, z.2) := rfl

/-- The actual inverse is the original inverse and the identity new coordinate. -/
theorem stabilize_symm_apply (e : SectionNeighborhoodEquiv iX pX iY pY)
    (V : Type*) [TopologicalSpace V] [Zero V] (z : Y × V) :
    (e.stabilize V).chart.symm z = (e.chart.symm z.1, z.2) := rfl

private theorem eq_of_chart_eq {e d : SectionNeighborhoodEquiv iX pX iY pY}
    (h : e.chart = d.chart) : e = d := by
  cases e
  cases d
  cases h
  rfl

/-- Stabilization commutes with the actual representative inverse. -/
theorem stabilize_symm (e : SectionNeighborhoodEquiv iX pX iY pY)
    (V : Type*) [TopologicalSpace V] [Zero V] :
    e.symm.stabilize V = (e.stabilize V).symm := by
  apply eq_of_chart_eq
  rfl

/-- Stabilization retains the original identity representative. -/
theorem stabilize_refl (i : C(B, X)) (p : C(X, B))
    (V : Type*) [TopologicalSpace V] [Zero V] :
    (SectionNeighborhoodEquiv.refl i p).stabilize V =
      SectionNeighborhoodEquiv.refl (sectionMap V i) (projectionMap V p) := by
  apply eq_of_chart_eq
  exact OpenPartialHomeomorph.refl_prod_refl

/-- Actual intersection-restricted composition commutes with stabilization. -/
theorem stabilize_trans (e : SectionNeighborhoodEquiv iX pX iY pY)
    (f : SectionNeighborhoodEquiv iY pY iZ pZ)
    (V : Type*) [TopologicalSpace V] [Zero V] :
    (e.trans f).stabilize V = (e.stabilize V).trans (f.stabilize V) := by
  apply eq_of_chart_eq
  change (e.chart.trans f.chart).prod (OpenPartialHomeomorph.refl V) =
    (e.chart.prod (OpenPartialHomeomorph.refl V)).trans
      (f.chart.prod (OpenPartialHomeomorph.refl V))
  rw [OpenPartialHomeomorph.prod_trans, OpenPartialHomeomorph.refl_trans]

namespace GermEq

/-- Product with the whole new factor preserves an actual common open
neighborhood on which the original representatives agree. -/
theorem stabilize {e d : SectionNeighborhoodEquiv iX pX iY pY} (h : GermEq e d)
    (V : Type*) [TopologicalSpace V] [Zero V] :
    GermEq (e.stabilize V) (d.stabilize V) := by
  obtain ⟨U, hsection, hsource, heq⟩ := h
  refine ⟨⟨(U : Set X) ×ˢ (univ : Set V), U.isOpen.prod isOpen_univ⟩,
    fun b => ⟨hsection b, mem_univ _⟩, ?_, ?_⟩
  · intro z hz
    exact ⟨⟨(hsource hz.1).1, mem_univ _⟩, (hsource hz.1).2, mem_univ _⟩
  · intro z hz
    exact Prod.ext (heq hz.1) rfl

/-- Pullback along the original zero slice reflects germ equality. The
stabilized agreement neighborhood need not be a product neighborhood. -/
theorem of_stabilize {e d : SectionNeighborhoodEquiv iX pX iY pY}
    (V : Type*) [TopologicalSpace V] [Zero V]
    (h : GermEq (e.stabilize V) (d.stabilize V)) : GermEq e d := by
  obtain ⟨U, hsection, hsource, heq⟩ := h
  let W : Opens X := ⟨(fun x : X => (x, (0 : V))) ⁻¹' (U : Set (X × V)),
    U.isOpen.preimage (continuous_id.prodMk continuous_const)⟩
  refine ⟨W, fun b => hsection b, ?_, ?_⟩
  · intro x hx
    have hs := hsource (show (x, (0 : V)) ∈ U from hx)
    exact ⟨hs.1.1, hs.2.1⟩
  · intro x hx
    exact congrArg Prod.fst (heq (show (x, (0 : V)) ∈ U from hx))

end GermEq

/-- Stabilization identifies exactly the same representative germs, with no
new identification caused by the added pointed factor. -/
theorem germEq_stabilize_iff (e d : SectionNeighborhoodEquiv iX pX iY pY)
    (V : Type*) [TopologicalSpace V] [Zero V] :
    GermEq (e.stabilize V) (d.stabilize V) ↔ GermEq e d :=
  ⟨GermEq.of_stabilize V, fun h => h.stabilize V⟩

end SectionNeighborhoodEquiv

namespace SectionNeighborhoodGerm

/-- Stabilization descends to the existing actual section-germ quotient. -/
@[expose] def stabilize (e : SectionNeighborhoodGerm iX pX iY pY)
    (V : Type*) [TopologicalSpace V] [Zero V] :
    SectionNeighborhoodGerm (sectionMap V iX) (projectionMap V pX)
      (sectionMap V iY) (projectionMap V pY) :=
  Quotient.map (fun a => a.stabilize V)
    (fun _ _ h => SectionNeighborhoodEquiv.GermEq.stabilize h V) e

/-- The quotient operation is represented by the literal original product map. -/
theorem stabilize_mk (e : SectionNeighborhoodEquiv iX pX iY pY)
    (V : Type*) [TopologicalSpace V] [Zero V] :
    (mk e).stabilize V = mk (e.stabilize V) := rfl

/-- Germ reflection makes the actual quotient stabilization injective. -/
theorem stabilize_injective (V : Type*) [TopologicalSpace V] [Zero V] :
    Function.Injective (fun e : SectionNeighborhoodGerm iX pX iY pY => e.stabilize V) := by
  intro e d heq
  obtain ⟨a, rfl⟩ := mk_surjective e
  obtain ⟨b, rfl⟩ := mk_surjective d
  apply (mk_eq_mk_iff a b).mpr
  apply (SectionNeighborhoodEquiv.germEq_stabilize_iff a b V).mp
  exact (mk_eq_mk_iff (a.stabilize V) (b.stabilize V)).mp heq

/-- The quotient identity retains the original stabilized section and projection. -/
theorem stabilize_refl (i : C(B, X)) (p : C(X, B))
    (V : Type*) [TopologicalSpace V] [Zero V] :
    (refl i p).stabilize V = refl (sectionMap V i) (projectionMap V p) := by
  change mk ((SectionNeighborhoodEquiv.refl i p).stabilize V) =
    mk (SectionNeighborhoodEquiv.refl (sectionMap V i) (projectionMap V p))
  rw [SectionNeighborhoodEquiv.stabilize_refl]

/-- Stabilization commutes with inversion of actual section germs. -/
theorem stabilize_symm (e : SectionNeighborhoodGerm iX pX iY pY)
    (V : Type*) [TopologicalSpace V] [Zero V] :
    e.symm.stabilize V = (e.stabilize V).symm := by
  obtain ⟨a, rfl⟩ := mk_surjective e
  change mk (a.symm.stabilize V) = mk ((a.stabilize V).symm)
  rw [SectionNeighborhoodEquiv.stabilize_symm]

/-- Stabilization commutes with heterogeneous quotient composition. -/
theorem stabilize_trans (e : SectionNeighborhoodGerm iX pX iY pY)
    (f : SectionNeighborhoodGerm iY pY iZ pZ)
    (V : Type*) [TopologicalSpace V] [Zero V] :
    (e.trans f).stabilize V = (e.stabilize V).trans (f.stabilize V) := by
  obtain ⟨a, rfl⟩ := mk_surjective e
  obtain ⟨b, rfl⟩ := mk_surjective f
  change mk ((a.trans b).stabilize V) = mk ((a.stabilize V).trans (b.stabilize V))
  rw [SectionNeighborhoodEquiv.stabilize_trans]

/-- On automorphism germs the actual product operation preserves the existing
homeomorphism multiplication order. This is not a stable colimit assertion. -/
@[expose] def stabilizeMonoidHom (i : C(B, X)) (p : C(X, B))
    (V : Type*) [TopologicalSpace V] [Zero V] :
    SectionNeighborhoodGerm i p i p →*
      SectionNeighborhoodGerm (sectionMap V i) (projectionMap V p)
        (sectionMap V i) (projectionMap V p) where
  toFun e := e.stabilize V
  map_one' := stabilize_refl i p V
  map_mul' e f := stabilize_trans f e V

end SectionNeighborhoodGerm
end Smoothability
