/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.HomeomorphismFamilyStabilization
public import Smoothability.Topology.SectionNeighborhoodStabilization
public import Smoothability.Topology.TopologicalFamilyGerm

/-! # Family-to-germ compatibility with actual stabilization

The stabilized section-neighborhood representative acts on `(P × F) × V`.
The stabilized family acts on `P × (F × V)`. The original product
reassociation is an actual section-neighborhood equivalence between these
two fixed-map objects. The representative square commutes exactly, including
the source domains, and therefore also commutes in the existing germ quotient.
No equality of different carriers or stable-colimit assertion is used.
-/

public section
noncomputable section

open Set

namespace Smoothability

namespace SectionNeighborhoodEquiv

variable (P F V : Type*) [TopologicalSpace P] [TopologicalSpace F] [Zero F]
  [TopologicalSpace V] [Zero V]

/-- Original product reassociation preserves the stabilized section and projection. -/
@[expose] def productReassociation :
    SectionNeighborhoodEquiv
      (MicrobundleStabilization.sectionMap V (productZeroSectionMap P F))
      (MicrobundleStabilization.projectionMap V (productProjectionMap P F))
      (productZeroSectionMap P (F × V)) (productProjectionMap P (F × V)) where
  chart := (Homeomorph.prodAssoc P F V).toOpenPartialHomeomorph
  source_section := fun _ => trivial
  target_section := fun _ => trivial
  map_section := fun _ => rfl
  map_projection := fun _ _ => rfl

/-- Every original point of the left-associated total space lies in the source. -/
theorem productReassociation_source :
    (productReassociation P F V).chart.source = univ := rfl

/-- The target is the entire original right-associated total space. -/
theorem productReassociation_target :
    (productReassociation P F V).chart.target = univ := rfl

/-- The actual forward coordinates merely reassociate the original three factors. -/
theorem productReassociation_apply (z : (P × F) × V) :
    (productReassociation P F V).chart z = (z.1.1, (z.1.2, z.2)) := rfl

/-- The inverse restores the original association with all coordinates unchanged. -/
theorem productReassociation_symm_apply (z : P × (F × V)) :
    (productReassociation P F V).chart.symm z = ((z.1, z.2.1), z.2.2) := rfl

end SectionNeighborhoodEquiv

private theorem sectionNeighborhoodEquiv_eq_of_chart_eq
    {B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    {iX : C(B, X)} {pX : C(X, B)} {iY : C(B, Y)} {pY : C(Y, B)}
    {e d : SectionNeighborhoodEquiv iX pX iY pY} (h : e.chart = d.chart) : e = d := by
  cases e
  cases d
  cases h
  rfl

namespace TopologicalHomeomorphismFamily

variable {P F : Type*} [TopologicalSpace P] [TopologicalSpace F] [Zero F]
  (V : Type*) [TopologicalSpace V] [Zero V]

/-- Taking a family's actual representative commutes with stabilization through
the genuine reassociation, as an equality of complete neighborhood representatives. -/
theorem toSectionNeighborhoodEquiv_stabilize_square (e : TopologicalHomeomorphismFamily P F) :
    (e.toSectionNeighborhoodEquiv.stabilize V).trans
        (SectionNeighborhoodEquiv.productReassociation P F V) =
      (SectionNeighborhoodEquiv.productReassociation P F V).trans
        (stabilize V e).toSectionNeighborhoodEquiv := by
  apply sectionNeighborhoodEquiv_eq_of_chart_eq
  refine OpenPartialHomeomorph.ext _ _ ?_ ?_ ?_
  · intro z
    rfl
  · intro z
    rfl
  · ext z
    change ((True ∧ True) ∧ True) ↔ True ∧ True
    simp only [and_true]

/-- The actual representative square also commutes pointwise on the full original domain. -/
theorem toSectionNeighborhoodEquiv_stabilize_square_apply
    (e : TopologicalHomeomorphismFamily P F) (z : (P × F) × V) :
    (SectionNeighborhoodEquiv.productReassociation P F V).chart
        ((e.toSectionNeighborhoodEquiv.stabilize V).chart z) =
      (stabilize V e).toSectionNeighborhoodEquiv.chart
        ((SectionNeighborhoodEquiv.productReassociation P F V).chart z) := rfl

/-- Passing to the existing actual section-germ quotient preserves the same
heterogeneous square; the two differently associated total spaces are retained. -/
theorem toGerm_stabilize_square (e : TopologicalHomeomorphismFamily P F) :
    ((toGerm e).stabilize V).trans
        (SectionNeighborhoodGerm.mk (SectionNeighborhoodEquiv.productReassociation P F V)) =
      (SectionNeighborhoodGerm.mk (SectionNeighborhoodEquiv.productReassociation P F V)).trans
        (toGerm (stabilize V e)) := by
  change SectionNeighborhoodGerm.mk
      ((e.toSectionNeighborhoodEquiv.stabilize V).trans
        (SectionNeighborhoodEquiv.productReassociation P F V)) =
    SectionNeighborhoodGerm.mk
      ((SectionNeighborhoodEquiv.productReassociation P F V).trans
        (stabilize V e).toSectionNeighborhoodEquiv)
  rw [toSectionNeighborhoodEquiv_stabilize_square]

end TopologicalHomeomorphismFamily
end Smoothability
