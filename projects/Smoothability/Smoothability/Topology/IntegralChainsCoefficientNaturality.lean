/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralChainsCoefficientCohomology

/-! # Integral-chain coefficient comparison retains the actual cohomological pullbacks -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability

local instance integralChainsNaturalityLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable (k : Type) [CommRing k]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The integral-chain comparison commutes with the original singular cochain pullback. -/
theorem integralChainsCoefficientCochainEquiv_naturality (f : C(X, Y)) (n : ℕ)
    (φ : (integralChainsCoefficientCochains k Y).X n) :
    integralChainsCoefficientCochainEquiv k X n
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)).f n ≫ φ) =
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of k k)).f n ≫
      integralChainsCoefficientCochainEquiv k Y n φ := by
  apply (TauCeti.cochainValuesEquiv k (ModuleCat.of k k)
    (TopCat.toSSet.obj (TopCat.of X)) n).injective
  funext σ
  erw [integralChainsCoefficientCochainEquiv_values,
    TauCeti.cochainValuesEquiv_chainComplexMap, TauCeti.cochainValuesEquiv_chainComplexMap,
    integralChainsCoefficientCochainEquiv_values]

/-- The actual cochain complexes form the expected coefficient-comparison square. -/
theorem integralChainsCoefficientCochainIso_naturality (f : C(X, Y)) :
    TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
      (M := ModuleCat.of ℤ k) (TopCat.ofHom f) ≫ (integralChainsCoefficientCochainIso k X).hom =
    (integralChainsCoefficientCochainIso k Y).hom ≫
      ((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex (.up ℕ)).map
        (TopCat.singularCochainComplexMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k) (TopCat.ofHom f)) := by
  ext n φ : 3
  change integralChainsCoefficientCochainEquiv k X n
      ((TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ k) (TopCat.ofHom f)).f n φ) =
    (TopCat.singularCochainComplexMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom f)).f n (integralChainsCoefficientCochainEquiv k Y n φ)
  erw [TopCat.singularCochainComplexMap_f_apply, TopCat.singularCochainComplexMap_f_apply]
  exact integralChainsCoefficientCochainEquiv_naturality k f n φ

/-- The integral-chain cohomology comparison commutes with original continuous pullbacks. -/
theorem integralChainsCoefficientCohomologyEquiv_naturality (f : C(X, Y)) (n : ℕ)
    (a : (integralChainsCoefficientCochains k Y).homology n) :
    integralChainsCoefficientCohomologyEquiv k X n
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ k) (TopCat.ofHom f) n a) =
      singularModuleCohomologyMap k n f (integralChainsCoefficientCohomologyEquiv k Y n a) := by
  let fℤ := TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
    (M := ModuleCat.of ℤ k) (TopCat.ofHom f)
  let fₖ := TopCat.singularCochainComplexMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (TopCat.ofHom f)
  have h := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (integralChainsCoefficientCochainIso_naturality k f)
  erw [HomologicalComplex.homologyMap_comp fℤ ((integralChainsCoefficientCochainIso k X).hom) n,
    HomologicalComplex.homologyMap_comp ((integralChainsCoefficientCochainIso k Y).hom)
      (((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex
        (.up ℕ)).map fₖ) n] at h
  have hn := homologyRestrictIntegerIso_naturality k _ n fₖ
  have he := congrArg (fun g => g ≫
    (homologyRestrictIntegerIso k
      ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) n).hom) h
  erw [Category.assoc, Category.assoc, hn, ← Category.assoc] at he
  exact ConcreteCategory.congr_hom he a

end Smoothability
