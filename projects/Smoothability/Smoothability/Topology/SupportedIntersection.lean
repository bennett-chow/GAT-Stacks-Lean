/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCupEvaluation

/-! # Actual localization of a supported integral intersection class -/

public section
noncomputable section

open CategoryTheory

namespace Smoothability

variable (k : Type) [CommRing k]
local notation "Rₖ" => ModuleCat.of k k

/-- A supported cup evaluation localizes through the original map of relative classes. -/
theorem supportedIntersection_localization {P Q : TopPair.{0}} (f : P ⟶ Q)
    (c : relativeModuleHomology k P 4) (u : singularModuleHomology k 4 Q.fst)
    (hc : TopPair.singularHomologyMap f Rₖ 4 c = Q.singularHomologyπ Rₖ 4 u)
    (a : Q.singularCohomology Rₖ k Rₖ 2) (b : singularModuleCohomology k 2 Q.fst) :
    relativeModuleIntersection k P c (TopPair.singularCohomologyMap f 2 a)
      (TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2 b) =
    singularModuleIntersection k u (Q.singularCohomologyπ Rₖ k Rₖ 2 a) b := by
  change relativeModuleEvaluation k P 4
    (relativeSingularCup k P 2 2 4 rfl (TopPair.singularCohomologyMap f 2 a)
      (TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2 b)) c = _
  rw [relativeSingularCup_naturality, relativeModuleEvaluation_natural, hc,
    relativeSingularCup_evaluation_absolute]
  rfl

/-- The absolute image of a relative class vanishes after restriction to the subspace. -/
theorem relativeCohomology_absolute_restrict_zero (P : TopPair.{0}) (n : ℕ)
    (a : P.singularCohomology Rₖ k Rₖ n) :
    TopCat.singularCohomologyMap P.map n (P.singularCohomologyπ Rₖ k Rₖ n a) = 0 :=
  ConcreteCategory.congr_hom (P.singularCohomologyπ_comp_singularCohomologyMap Rₖ k Rₖ n) a

/-- Any actual map into the discarded subspace kills the supported absolute class. -/
theorem relativeCohomology_absolute_pullback_zero (P : TopPair.{0}) (n : ℕ)
    {X : TopCat.{0}} (f : X ⟶ P.snd) (g : X ⟶ P.fst) (h : f ≫ P.map = g)
    (a : P.singularCohomology Rₖ k Rₖ n) :
    TopCat.singularCohomologyMap g n (P.singularCohomologyπ Rₖ k Rₖ n a) = 0 := by
  rw [← h, TopCat.singularCohomologyMap_comp]
  change TopCat.singularCohomologyMap f n
    (TopCat.singularCohomologyMap P.map n (P.singularCohomologyπ Rₖ k Rₖ n a)) = 0
  rw [relativeCohomology_absolute_restrict_zero, map_zero]

end Smoothability
