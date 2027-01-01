/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralRelativeHomologyCoefficients
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCochains
public import TauCeti.AlgebraicTopology.Cohomology.Relative

/-! # Comparing the original relative integral cochains with ordinary relative cochains

The comparison uses the kernels of the actual restriction maps. It preserves
both pullback and the map to absolute cohomology.
-/

public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology DifferentialGeometry.Topology

namespace Smoothability

local instance integralRelativeCoefficientLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The kernel presentation and the dual relative-chain presentation agree. -/
@[expose] def integralRelativeCochainsModuleIso (A : Set X) :
    integralRelativeCochains A ≅
      (TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplex
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) :=
  kernel.mapIso _
      (TopCat.singularCochainComplexMap
        (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopPair.ofSubset (X := TopCat.of X) A).map)
      (integralSingularCochainsModuleIso X) (integralSingularCochainsModuleIso A)
      (integralSingularCochainsModuleIso_naturality A (singularSubspaceInclusion A)) ≪≫
    (limit.isLimit _).conePointUniqueUpToIso
      ((TopPair.ofSubset (X := TopCat.of X) A).shortExact_singularCochainComplexShortComplex
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).fIsKernel

/-- The comparison commutes with inclusion into the ambient cochain complex. -/
theorem integralRelativeCochainsModuleIso_inclusion (A : Set X) :
    (integralRelativeCochainsModuleIso A).hom ≫
      ((TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplexShortComplex
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).f =
    integralRelativeCochainInclusion A ≫ (integralSingularCochainsModuleIso X).hom := by
  refine (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·)
      (IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero)).trans ?_
  exact kernel.lift_ι _ _ _

/-- The comparison commutes with the original induced maps of pairs. -/
theorem integralRelativeCochainsModuleIso_naturality (f : C(X, Y))
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) :
    integralRelativeCochainMap f hf ≫ (integralRelativeCochainsModuleIso A).hom =
      (integralRelativeCochainsModuleIso B).hom ≫
        TopPair.singularCochainComplexMap
          (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TopPair.ofSubsetMap (TopCat.ofHom f) hf) := by
  let P := TopPair.ofSubset (X := TopCat.of X) A
  let R := ModuleCat.of ℤ ℤ
  let j : P.singularCochainComplex R ℤ R ⟶
      (TopCat.of X).singularCochainComplex R ℤ R :=
    (P.singularCochainComplexShortComplex R ℤ R).f
  let : Mono j := (P.shortExact_singularCochainComplexShortComplex R ℤ R).mono_f
  have h := (TopPair.singularCochainComplexShortComplexMap
    (R := R) (k := ℤ) (M := R) (TopPair.ofSubsetMap (TopCat.ofHom f) hf)).comm₁₂
  rw [TopPair.singularCochainComplexShortComplexMap_τ₁,
    TopPair.singularCochainComplexShortComplexMap_τ₂, TopPair.ofSubsetMap_fst] at h
  apply (cancel_mono j).mp
  calc
    _ = integralRelativeCochainMap f hf ≫
        ((integralRelativeCochainsModuleIso A).hom ≫ j) := Category.assoc _ _ _
    _ = integralRelativeCochainMap f hf ≫
        (integralRelativeCochainInclusion A ≫ (integralSingularCochainsModuleIso X).hom) :=
      congrArg (integralRelativeCochainMap f hf ≫ ·)
        (integralRelativeCochainsModuleIso_inclusion A)
    _ = (integralRelativeCochainMap f hf ≫ integralRelativeCochainInclusion A) ≫
        (integralSingularCochainsModuleIso X).hom := (Category.assoc _ _ _).symm
    _ = (integralRelativeCochainInclusion B ≫ integralSingularCochainMap f) ≫
        (integralSingularCochainsModuleIso X).hom :=
      congrArg (· ≫ (integralSingularCochainsModuleIso X).hom)
        (integralRelativeCochainMap_inclusion f hf)
    _ = integralRelativeCochainInclusion B ≫
        (integralSingularCochainMap f ≫ (integralSingularCochainsModuleIso X).hom) :=
      Category.assoc _ _ _
    _ = integralRelativeCochainInclusion B ≫ ((integralSingularCochainsModuleIso Y).hom ≫
        TopCat.singularCochainComplexMap (R := R) (k := ℤ) (M := R) (TopCat.ofHom f)) :=
      congrArg (integralRelativeCochainInclusion B ≫ ·)
        (integralSingularCochainsModuleIso_naturality X f)
    _ = (integralRelativeCochainInclusion B ≫ (integralSingularCochainsModuleIso Y).hom) ≫
        TopCat.singularCochainComplexMap (R := R) (k := ℤ) (M := R) (TopCat.ofHom f) :=
      (Category.assoc _ _ _).symm
    _ = ((integralRelativeCochainsModuleIso B).hom ≫
        ((TopPair.ofSubset (X := TopCat.of Y) B).singularCochainComplexShortComplex R ℤ R).f) ≫
        TopCat.singularCochainComplexMap (R := R) (k := ℤ) (M := R) (TopCat.ofHom f) :=
      congrArg (· ≫ TopCat.singularCochainComplexMap
        (R := R) (k := ℤ) (M := R) (TopCat.ofHom f))
        (integralRelativeCochainsModuleIso_inclusion B).symm
    _ = (integralRelativeCochainsModuleIso B).hom ≫
        (((TopPair.ofSubset (X := TopCat.of Y) B).singularCochainComplexShortComplex R ℤ R).f ≫
          TopCat.singularCochainComplexMap (R := R) (k := ℤ) (M := R) (TopCat.ofHom f)) :=
      Category.assoc _ _ _
    _ = (integralRelativeCochainsModuleIso B).hom ≫
        (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := R)
          (TopPair.ofSubsetMap (TopCat.ofHom f) hf) ≫ j) :=
      congrArg ((integralRelativeCochainsModuleIso B).hom ≫ ·) h.symm
    _ = _ := (Category.assoc _ _ _).symm

/-- The original relative integral cohomology agrees with ordinary integral cohomology. -/
@[expose] def integralRelativeCohomologyModuleEquiv (n : ℕ) (A : Set X) :
    integralRelativeCohomology n A ≃ₗ[ℤ]
      (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso
    (integralRelativeCochainsModuleIso A)).toLinearEquiv

/-- Forgetting relative support commutes with the coefficient comparison. -/
theorem integralRelativeCohomologyModuleEquiv_absolute (n : ℕ) (A : Set X)
    (a : integralRelativeCohomology n A) :
    (TopPair.ofSubset (X := TopCat.of X) A).singularCohomologyπ
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n
        (integralRelativeCohomologyModuleEquiv n A a) =
      integralSingularCohomologyModuleEquiv X n
        (integralRelativeToAbsoluteCohomology n A a) := by
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (integralRelativeCochainsModuleIso_inclusion A)
  erw [HomologicalComplex.homologyMap_comp (integralRelativeCochainsModuleIso A).hom
    ((TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplexShortComplex
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).f n,
    HomologicalComplex.homologyMap_comp (integralRelativeCochainInclusion A)
      (integralSingularCochainsModuleIso X).hom n] at h
  exact ConcreteCategory.congr_hom h a

/-- Pullback uses the same map of pairs on both sides of the comparison. -/
theorem integralRelativeCohomologyModuleEquiv_naturality (n : ℕ) (f : C(X, Y))
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (a : integralRelativeCohomology n B) :
    integralRelativeCohomologyModuleEquiv n A (integralRelativeCohomologyMap n f hf a) =
      TopPair.singularCohomologyMap
        (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopPair.ofSubsetMap (TopCat.ofHom f) hf) n
        (integralRelativeCohomologyModuleEquiv n B a) := by
  have h := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (integralRelativeCochainsModuleIso_naturality f hf)
  erw [HomologicalComplex.homologyMap_comp (integralRelativeCochainMap f hf)
    (integralRelativeCochainsModuleIso A).hom n,
    HomologicalComplex.homologyMap_comp (integralRelativeCochainsModuleIso B).hom
      (TopPair.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ ℤ) (TopPair.ofSubsetMap (TopCat.ofHom f) hf)) n] at h
  exact ConcreteCategory.congr_hom h a

end Smoothability
