/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Relative

/-! # Relative cochains and projective chain comparisons

A quasi-isomorphism between nonnegative projective chain complexes is a homotopy equivalence.
Consequently applying `Hom(-, M)` preserves this particular quasi-isomorphism, without any
injectivity assumption on the coefficient module. This applies to relative small singular chains.
-/

public section
noncomputable section

open CategoryTheory Limits Opposite

universe v u w

namespace Smoothability

/-- Relative simplicial chain modules with projective coefficients are projective objects. -/
theorem relativeChainModule_projective
    {k : Type w} [Ring k] (R : ModuleCat.{w} k) [Module.Projective k R]
    (P : SSetPair.{w}) (n : ℕ) : Projective ((P.chainComplex R).X n) := by
  have : Module.Projective k ((P.right.chainComplex R).X n) :=
    SSet.projective_chainComplex_X P.right R n
  have : Projective ((P.right.chainComplex R).X n) :=
    ModuleCat.projective_of_categoryTheory_projective _
  exact SSetPair.projective_chainComplex_X R P n

/-- Applying `Hom(-, M)` to a quasi-isomorphism of nonnegative projective chain complexes gives
a quasi-isomorphism. The projective hypothesis justifies this even for integer coefficients. -/
theorem quasiIso_linearYonedaMap_of_projective
    {C : Type u} [Category.{v} C] [Abelian C] (k : Type*) [Ring k] [Linear k C]
    (M : C) {K L : ChainComplex C ℕ} [∀ n, Projective (K.X n)]
    [∀ n, Projective (L.X n)] (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((TauCeti.ChainComplex.linearYonedaFunctor k M).map f.op) := by
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective f).mp inferInstance
  rw [← he, ← HomotopyEquiv.linearYonedaFunctorMap_hom]
  infer_instance

/-- A homology equivalence of simplicial pairs induces a cohomology equivalence when its chain
coefficient module is projective. Both maps here are induced by the original map of pairs. -/
theorem isIso_relativeCohomologyMap_of_homology
    {k : Type w} [CommRing k] (R M : ModuleCat.{w} k) [Module.Projective k R]
    {P Q : SSetPair.{w}} (f : P ⟶ Q)
    (hf : ∀ n, IsIso (SSetPair.homologyMap f R n)) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor k M).map
        (SSetPair.chainComplexMap f R).op) n) := by
  let : ∀ i, Projective ((P.chainComplex R).X i) := relativeChainModule_projective R P
  let : ∀ i, Projective ((Q.chainComplex R).X i) := relativeChainModule_projective R Q
  have : QuasiIso (SSetPair.chainComplexMap f R) :=
    ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).mpr (hf i)⟩
  have := quasiIso_linearYonedaMap_of_projective k M (SSetPair.chainComplexMap f R)
  infer_instance

/-- The inclusion of relative singular chains subordinate to an open cover induces an
isomorphism on cohomology with arbitrary module coefficients over the same ring. -/
theorem isIso_relativeSmallCohomologyMap
    {k : Type w} [CommRing k] (R M : ModuleCat.{w} k) [Module.Projective k R]
    (P : TopPair.{w}) {ι : Type*} (U : ι → Set P.fst)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor k M).map
        (SSetPair.chainComplexMap
          ((TopPair.toSSetPair.obj P).restrictι (P.smallSingularSubcomplex U)) R).op) n) :=
  isIso_relativeCohomologyMap_of_homology R M _
    (P.isIso_homologyMap_restrictι_smallSingularSubcomplex R U hU hcov) n

end Smoothability
