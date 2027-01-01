/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechAugmentationNaturality
public import Smoothability.Topology.CechSingularComparison

/-! # Naturality of the actual Čech-to-singular comparison

The comparison commutes with the original continuous map of covered spaces. In particular,
refinement of an open cover preserves the resulting singular cohomology class.
-/

public section
noncomputable section
open CategoryTheory TopologicalSpace

universe u

namespace Smoothability
variable {X Y : TopCat.{u}} {ι κ : Type u} (U : ι → Opens X) (V : κ → Opens Y)
  (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, Set.MapsTo f (U i) (V (r i)))
  {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]
  [DiscreteTopology A] (hU : ⋃ i, (U i : Set X) = Set.univ)
  (hV : ⋃ j, (V j : Set Y) = Set.univ)

/-- The actual Čech-to-singular comparison is natural for maps of covered spaces. -/
theorem continuousCechToSingularCohomology_natural (n : ℕ) :
    cechCoveredCohomologyMap (R := R) (A := A) (fun i => (U i : Set X))
        (fun j => (V j : Set Y)) f.hom r hf n ≫
      continuousCechToSingularCohomology U hU n =
        continuousCechToSingularCohomology V hV n ≫
          TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
            (M := ModuleCat.of R A) f n := by
  let aU := HomologicalComplex.homologyMap
    (singularToCechSingularCochainMap U (ModuleCat.of R R) (ModuleCat.of R A)) n
  let aV := HomologicalComplex.homologyMap
    (singularToCechSingularCochainMap V (ModuleCat.of R R) (ModuleCat.of R A)) n
  have : IsIso aU := singularToCechSingularCohomologyMap_isIso U _ _ hU n
  have htotal := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (continuousCechToSingularTotal_natural (R := R) (A := A) U V f r hf)
  have haug := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (singularToCechSingularCochainMap_natural (R := R) (A := A) U V f r hf)
  simp only [HomologicalComplex.homologyMap_comp] at htotal haug
  apply (cancel_mono aU).mp
  rw [Category.assoc, continuousCechToSingularCohomology_comp_augmentation]
  change _ = continuousCechToSingularCohomology V hV n ≫
    (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
      (M := ModuleCat.of R A) f n ≫ aU)
  rw [haug, ← Category.assoc, continuousCechToSingularCohomology_comp_augmentation]
  exact htotal.symm

/-- Refining a cover leaves the singular image of each continuous Čech class unchanged. -/
theorem continuousCechToSingularCohomology_refinement
    {τ : Type u} (W : τ → Opens X) (hW : ⋃ i, (W i : Set X) = Set.univ)
    (s : τ → ι) (hs : ∀ i, (W i : Set X) ⊆ U (s i)) (n : ℕ) :
    cechCoveredCohomologyMap (R := R) (A := A) (fun i => (W i : Set X))
        (fun j => (U j : Set X)) (ContinuousMap.id X) s hs n ≫
      continuousCechToSingularCohomology W hW n =
        continuousCechToSingularCohomology U hU n := by
  have hid : (𝟙 X : X ⟶ X).hom = ContinuousMap.id X := rfl
  simpa only [TopCat.singularCohomologyMap_id, Category.comp_id, hid] using
    continuousCechToSingularCohomology_natural (R := R) (A := A) W U (𝟙 X) s hs hW hU n

end Smoothability
