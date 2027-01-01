/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechTotalDifferential
public import Smoothability.Topology.CechContinuousCohomology

/-! # The canonical map from continuous Čech cohomology to actual singular cohomology

The map uses original vertex evaluation in the actual Čech–singular total complex, followed by
the inverse of the original augmentation on cohomology. An arbitrary open cover suffices for this
map; it is not claimed to be an isomorphism without further hypotheses on intersections.
-/

public section
noncomputable section
open CategoryTheory TopologicalSpace

universe u

namespace Smoothability
variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
  {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]
  [DiscreteTopology A] (hU : ⋃ i, (U i : Set X) = Set.univ)

/-- The canonical comparison from continuous Čech cohomology to the original singular cohomology. -/
@[expose] def continuousCechToSingularCohomology (n : ℕ) :
    CechContinuousCohomology (R := R) (A := A) (fun i => (U i : Set X)) n ⟶
      TopCat.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R A) X n :=
  HomologicalComplex.homologyMap (continuousCechToSingularTotal (R := R) (A := A) U) n ≫
    (singularCechSingularCohomologyIso U (ModuleCat.of R R) (ModuleCat.of R A) hU n).inv

/-- Applying the actual singular augmentation comparison recovers the cohomology class of the
original vertex-evaluation cochain map. -/
theorem continuousCechToSingularCohomology_comp_augmentation (n : ℕ) :
    continuousCechToSingularCohomology (R := R) (A := A) U hU n ≫
      HomologicalComplex.homologyMap
        (singularToCechSingularCochainMap U (ModuleCat.of R R) (ModuleCat.of R A)) n =
          HomologicalComplex.homologyMap (continuousCechToSingularTotal (R := R) (A := A) U) n := by
  let e := singularCechSingularCohomologyIso U (ModuleCat.of R R) (ModuleCat.of R A) hU n
  change (_ ≫ e.inv) ≫ e.hom = _
  rw [Category.assoc, e.inv_hom_id, Category.comp_id]


/-- A zero Čech class maps to zero in actual singular cohomology. -/
theorem continuousCechToSingularCohomology_zero (n : ℕ) :
    continuousCechToSingularCohomology (R := R) (A := A) U hU n 0 = 0 :=
  map_zero _

end Smoothability
