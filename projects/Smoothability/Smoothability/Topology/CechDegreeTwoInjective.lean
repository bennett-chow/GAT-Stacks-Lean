/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechDegreeTwoPrimitive
public import Smoothability.Topology.CochainBoundaryReflection
public import Smoothability.Topology.CechCoverCohomology

/-! # Degree-two injectivity of the actual Čech-to-singular comparison

Local path connectedness permits recovery of continuous coefficients from singular zero-cocycles.
Vanishing of first cohomology on the degree-zero nerve removes the vertical part of a primitive.
No contractibility hypothesis on higher cover intersections is required for this injectivity.
-/

public section
noncomputable section
open CategoryTheory Limits TopologicalSpace

universe u

namespace Smoothability
variable {X : TopCat.{u}} [LocallyPathConnectedSpace X] {ι : Type u} (U : ι → Opens X)
  {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]
  [DiscreteTopology A]

/-- If the actual disjoint cover space has vanishing first cohomology, the canonical comparison
into the actual total complex is injective in degree two. -/
theorem continuousCechToSingularTotal_two_injective
    (hH : IsZero (TopCat.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R A)
      (CechNerveSpace U 0) 1)) :
    Function.Injective (HomologicalComplex.homologyMap
      (continuousCechToSingularTotal (R := R) (A := A) U) 2) := by
  apply cochain_homologyMap_injective_of_reflects_boundaries _ 1
  intro z _ b hb
  exact exists_cech_primitive_of_total_primitive U hH z b hb

/-- For a locally path connected space and a cover whose disjoint union has zero first
cohomology, the original Čech-to-singular cohomology map is injective in degree two. -/
theorem continuousCechToSingularCohomology_two_injective
    (hU : ⋃ i, (U i : Set X) = Set.univ)
    (hH : IsZero (TopCat.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R A)
      (CechNerveSpace U 0) 1)) :
    Function.Injective (continuousCechToSingularCohomology (R := R) (A := A) U hU 2) := by
  have hi := (ModuleCat.mono_iff_injective
    (singularCechSingularCohomologyIso U (ModuleCat.of R R) (ModuleCat.of R A) hU 2).inv).mp
      inferInstance
  exact hi.comp (continuousCechToSingularTotal_two_injective U hH)

/-- Vanishing first cohomology of each original cover member suffices for degree-two injectivity.
Higher intersections need not be contractible or cohomologically acyclic. -/
theorem continuousCechToSingularCohomology_two_injective_of_cover
    (hU : ⋃ i, (U i : Set X) = Set.univ)
    (hH : ∀ i, IsZero (TopCat.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R A)
      (TopCat.of (U i)) 1)) :
    Function.Injective (continuousCechToSingularCohomology (R := R) (A := A) U hU 2) :=
  continuousCechToSingularCohomology_two_injective U hU
    (cechNerveZero_cohomology_isZero U (ModuleCat.of R A) 1 hH)

end Smoothability
