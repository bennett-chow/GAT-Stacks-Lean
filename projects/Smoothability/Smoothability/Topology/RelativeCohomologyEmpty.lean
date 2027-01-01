/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCochainComparison

/-! # Relative cohomology of an empty ambient space

An isomorphic subspace inclusion has zero relative chains and hence zero cohomology.
In particular, relative cohomology of an empty original ambient space is zero in every degree,
with arbitrary module coefficients over a commutative ring.
-/

public section

open CategoryTheory Limits Opposite TauCeti.ChainComplex
noncomputable section
universe w
namespace Smoothability
variable {k : Type w} [CommRing k] (R M : ModuleCat.{w} k)

/-- An isomorphic subspace inclusion has zero relative cohomology in every degree. -/
theorem isZero_relativeCohomology_of_isIso_inclusion (P : TopPair.{w}) [IsIso P.map] (n : ℕ) :
    IsZero (P.singularCohomology R k M n) := by
  have : IsIso (TopPair.toSSetPair.obj P).hom := by
    rw [TopPair.toSSetPair_obj_hom P]
    exact Functor.map_isIso TopCat.toSSet P.map
  have hz := SSetPair.isZero_chainComplex (TopPair.toSSetPair.obj P) R
  exact (HomologicalComplex.homologyFunctor (ModuleCat k) (.up ℕ) n).map_isZero
    ((linearYonedaFunctor k M).map_isZero hz.op)

/-- Original relative cohomology vanishes when the original ambient space is empty. -/
theorem isZero_relativeCohomology_of_isEmpty (P : TopPair.{w}) [IsEmpty P.fst] (n : ℕ) :
    IsZero (P.singularCohomology R k M n) := by
  let : IsEmpty P.snd := Function.isEmpty (fun x : P.snd => P.map x)
  let e := TopCat.isoOfHomeo (X := P.snd) (Y := P.fst) Homeomorph.empty
  have he : P.map = e.hom := by
    apply TopCat.ext
    intro x
    exact isEmptyElim x
  have : IsIso P.map := by rw [he]; exact e.isIso_hom
  exact isZero_relativeCohomology_of_isIso_inclusion R M P n

end Smoothability
