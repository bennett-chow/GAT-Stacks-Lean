/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.RelativeCohomologyEmpty
/-! # Original relative homology and maps of pairs with empty ambient spaces. -/
public section
open CategoryTheory Limits
noncomputable section
universe w
namespace Smoothability
variable {k : Type w} [CommRing k] (R : ModuleCat.{w} k)

theorem isZero_relativeHomology_of_isEmpty (P : TopPair.{w}) [IsEmpty P.fst] (n : ℕ) :
    IsZero (P.singularHomology R n) := by
  let : IsEmpty P.snd := Function.isEmpty (fun x : P.snd => P.map x)
  let e := TopCat.isoOfHomeo (X := P.snd) (Y := P.fst) Homeomorph.empty
  have he : P.map = e.hom := by
    apply TopCat.ext
    intro x
    exact isEmptyElim x
  have : IsIso P.map := by rw [he]; exact e.isIso_hom
  have : IsIso (TopPair.toSSetPair.obj P).hom := by
    rw [TopPair.toSSetPair_obj_hom]
    exact Functor.map_isIso TopCat.toSSet P.map
  exact (HomologicalComplex.homologyFunctor (ModuleCat k) (.down ℕ) n).map_isZero
    (SSetPair.isZero_chainComplex (TopPair.toSSetPair.obj P) R)

theorem isIso_relativeHomologyMap_of_isEmpty {P Q : TopPair.{w}}
    [IsEmpty P.fst] [IsEmpty Q.fst] (f : P ⟶ Q) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap f R n) :=
  (isZero_relativeHomology_of_isEmpty R P n).isIso
    (isZero_relativeHomology_of_isEmpty R Q n) _
end Smoothability
