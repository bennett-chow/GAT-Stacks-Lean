/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeProductCupBijective
public import Smoothability.Topology.RankFourFiberCycle

/-! # Projection cup for an actual real rank-four fiber

For the punctured real fiber, all homological conditions needed by the product-cup inverse
are proved from the rank. The class is an actual generator of the original relative
cohomology. The base can be empty or disconnected, and its homology need not be finite.
-/

public section
noncomputable section
open CategoryTheory
namespace Smoothability

variable (K : Type) [Field K] (X : TopCat.{0})
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Cup with a generating original rank-four fiber class identifies base cohomology with
relative product cohomology through the actual two projections. -/
theorem relativeSingularCup_rankFour_product_bijective
    (hF : Module.finrank ℝ F = 4) (q : ℕ)
    (u : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 4)
    (hu : Submodule.span K ({u} : Set
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) 4)) = ⊤) :
    Function.Bijective (fun a : X.singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) q =>
      relativeSingularCup K
        (topPairProdLeft X (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F)))) 4 q (4 + q) rfl
        (TopPair.singularCohomologyMap
          (topPairProdLeftSnd X (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F)))) 4 u)
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.fst : C(X × F, X))) q a)) := by
  obtain ⟨z, huz, hz⟩ := exists_normalized_rankFourFiberCycle K F hF u hu
  exact RelativeProductCupBijective.relativeSingularCup_projection_bijective_four K X
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))) q u z huz hz
      (fun j _ hj => subsingleton_rankFourFiberHomology K F hF j hj)

end Smoothability
