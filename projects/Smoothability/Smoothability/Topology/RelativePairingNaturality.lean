/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeIntersection

/-! # Naturality and orientation reversal of the actual relative intersection pairing -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability

variable (k : Type) [CommRing k] (P : TopPair.{0})
variable [Subsingleton (singularModuleCohomology k 1 P.snd)]
  [Subsingleton (singularModuleCohomology k 2 P.snd)]

/-- Negating the original relative top class negates its actual intersection pairing. -/
theorem relativeIntersectionForm_neg (c : relativeModuleHomology k P 4) :
    relativeIntersectionForm k P (-c) = -relativeIntersectionForm k P c := by
  ext a b
  exact map_neg (relativeModuleEvaluation k P 4
    (relativeSingularCup k P 2 2 4 rfl ((relativeCohomologyTwoEquiv k P).symm a) b)) c

variable {Q : TopPair.{0}}
variable [Subsingleton (singularModuleCohomology k 1 Q.snd)]
  [Subsingleton (singularModuleCohomology k 2 Q.snd)]

/-- Relative lifting of degree-two classes commutes with the actual pullback of a pair map. -/
theorem relativeCohomologyTwoEquiv_symm_naturality (f : P ⟶ Q)
    (a : singularModuleCohomology k 2 Q.fst) :
    (relativeCohomologyTwoEquiv k P).symm
      (TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2 a) =
      TopPair.singularCohomologyMap f 2 ((relativeCohomologyTwoEquiv k Q).symm a) := by
  apply (relativeCohomologyTwoEquiv k P).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
    (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) f 2)
      ((relativeCohomologyTwoEquiv k Q).symm a)
  change TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2
    ((relativeCohomologyTwoEquiv k Q) ((relativeCohomologyTwoEquiv k Q).symm a)) = _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

/-- The relative pairing is natural for the actual relative pushforward and absolute pullbacks. -/
theorem relativeIntersectionForm_naturality (f : P ⟶ Q)
    (c : relativeModuleHomology k P 4) (a b : singularModuleCohomology k 2 Q.fst) :
    relativeIntersectionForm k P c
      (TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2 a)
      (TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2 b) =
      relativeIntersectionForm k Q (TopPair.singularHomologyMap f (ModuleCat.of k k) 4 c) a b := by
  rw [relativeIntersectionForm_apply, relativeCohomologyTwoEquiv_symm_naturality,
    relativeSingularCup_naturality, relativeModuleEvaluation_natural]
  rfl

end Smoothability
