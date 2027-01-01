/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralCohomologyCoefficients
public import Smoothability.Topology.RelativeCupEvaluation
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality

/-! # The original integral relative homology and ordinary relative singular homology -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology DifferentialGeometry.Topology

namespace Smoothability

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Removing the coefficient lift commutes with each actual singular chain map. -/
theorem integralSingularChainsModuleIso_naturality (f : C(X, Y)) :
    integralSingularChainMap f ≫ (integralSingularChainsModuleIso Y).hom =
      (integralSingularChainsModuleIso X).hom ≫
        SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) := by
  exact (((singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).hom.naturality
      (TopCat.ofHom f))

/-- The original cokernel and the ordinary relative complex agree through the actual
coefficient isomorphism and their quotient universal properties. -/
@[expose] def integralRelativeChainsModuleIso (A : Set X) :
    integralRelativeChains A ≅
      (TopPair.ofSubset (X := TopCat.of X) A).singularChainComplex (ModuleCat.of ℤ ℤ) :=
  cokernel.mapIso _
      (SSet.chainComplexMap (TopCat.toSSet.map
        (TopPair.ofSubset (X := TopCat.of X) A).map) (ModuleCat.of ℤ ℤ))
      (integralSingularChainsModuleIso A) (integralSingularChainsModuleIso X)
      (integralSingularChainsModuleIso_naturality (singularSubspaceInclusion A)) ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso
      ((TopPair.ofSubset (X := TopCat.of X) A).isColimitCokernelCoforkSingularChainComplex
        (ModuleCat.of ℤ ℤ))

/-- The comparison preserves the actual absolute-to-relative quotient map. -/
theorem integralRelativeChainsModuleIso_π (A : Set X) :
    (integralRelativeChainSequence A).g ≫ (integralRelativeChainsModuleIso A).hom =
      (integralSingularChainsModuleIso X).hom ≫
        (TopPair.ofSubset (X := TopCat.of X) A).singularChainComplexπ (ModuleCat.of ℤ ℤ) := by
  refine (cokernel.π_desc_assoc _ _ _ _).trans <| (Category.assoc _ _ _).trans <|
    congrArg (_ ≫ ·) (IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one)

/-- Naturality of the actual relative chain comparison. -/
theorem integralRelativeChainsModuleIso_naturality (f : C(X, Y))
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) :
    integralRelativeChainMap f hf ≫ (integralRelativeChainsModuleIso B).hom =
      (integralRelativeChainsModuleIso A).hom ≫
        TopPair.singularChainComplexMap
          (TopPair.ofSubsetMap (TopCat.ofHom f) hf) (ModuleCat.of ℤ ℤ) := by
  have hP := TopPair.singularChainComplexπ_pair_naturality
    (TopPair.ofSubsetMap (TopCat.ofHom f) hf) (ModuleCat.of ℤ ℤ)
  rw [TopPair.ofSubsetMap_fst] at hP
  let := (integralRelativeChainSequence_shortExact A).epi_g
  apply (cancel_epi (integralRelativeChainSequence A).g).mp
  dsimp only [integralRelativeChainSequence]
  erw [← Category.assoc, integralRelativeChainMap_π f hf, Category.assoc,
    integralRelativeChainsModuleIso_π B, ← Category.assoc,
    integralSingularChainsModuleIso_naturality f, Category.assoc,
    hP,
    ← Category.assoc, ← integralRelativeChainsModuleIso_π A, Category.assoc]

/-- The original relative homology is the ordinary relative homology with integer coefficients. -/
@[expose] def integralRelativeHomologyModuleEquiv (n : ℕ) (A : Set X) :
    integralRelativeHomology n A ≃ₗ[ℤ]
      relativeModuleHomology ℤ (TopPair.ofSubset (X := TopCat.of X) A) n :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso
    (integralRelativeChainsModuleIso A)).toLinearEquiv

/-- The relative comparison carries the original absolute restriction to the ordinary quotient. -/
theorem integralRelativeHomologyModuleEquiv_absolute (n : ℕ) (A : Set X)
    (u : integralSingularHomology n X) :
    integralRelativeHomologyModuleEquiv n A (integralAbsoluteToRelative n A u) =
      (TopPair.ofSubset (X := TopCat.of X) A).singularHomologyπ (ModuleCat.of ℤ ℤ) n
        (integralSingularHomologyModuleEquiv n X u) := by
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (integralRelativeChainsModuleIso_π A)
  erw [HomologicalComplex.homologyMap_comp (integralRelativeChainSequence A).g
    (integralRelativeChainsModuleIso A).hom n,
    HomologicalComplex.homologyMap_comp (integralSingularChainsModuleIso X).hom
      ((TopPair.ofSubset (X := TopCat.of X) A).singularChainComplexπ (ModuleCat.of ℤ ℤ)) n] at h
  exact ConcreteCategory.congr_hom h u

/-- The coefficient comparison commutes with the actual induced map of every pair. -/
theorem integralRelativeHomologyModuleEquiv_naturality (n : ℕ) (f : C(X, Y))
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) (u : integralRelativeHomology n A) :
    integralRelativeHomologyModuleEquiv n B (integralRelativeHomologyMap n f hf u) =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf) (ModuleCat.of ℤ ℤ) n
        (integralRelativeHomologyModuleEquiv n A u) := by
  have h := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (integralRelativeChainsModuleIso_naturality f hf)
  erw [HomologicalComplex.homologyMap_comp (integralRelativeChainMap f hf)
    (integralRelativeChainsModuleIso B).hom n,
    HomologicalComplex.homologyMap_comp (integralRelativeChainsModuleIso A).hom
      (TopPair.singularChainComplexMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf)
        (ModuleCat.of ℤ ℤ)) n] at h
  exact ConcreteCategory.congr_hom h u

end Smoothability
