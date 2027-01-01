/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralChainsCoefficientCohomology
public import Smoothability.Topology.IntegralFirstCohomology

/-! # Original coefficient reduction and the integral universal coefficient map -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability

local instance integralCoefficientReductionLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable (k : Type) [CommRing k] (X : Type) [TopologicalSpace X]

/-- The integral-linear coefficient homomorphism into the underlying coefficient group. -/
@[expose] def integralCoefficientCast : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ k :=
  ModuleCat.ofHom (intLinearMapOfAdd (Int.castRingHom k).toAddMonoidHom)

/-- Changing the coefficient object of integral cochains gives the original ring-cochain map. -/
theorem integralCoefficientCast_cochain_comparison :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ
        (integralCoefficientCast k) ≫ (integralChainsCoefficientCochainIso k X).hom =
      singularCochainIntegerCastMap k X := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply (TauCeti.cochainValuesEquiv k (ModuleCat.of k k)
    (TopCat.toSSet.obj (TopCat.of X)) n).injective
  funext σ
  erw [HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ChainComplex.linearYonedaObjMap_f_hom_apply]
  change TauCeti.cochainValuesEquiv k (ModuleCat.of k k)
      (TopCat.toSSet.obj (TopCat.of X)) n
      (integralChainsCoefficientCochainEquiv k X n (φ ≫ integralCoefficientCast k)) σ = _
  erw [integralChainsCoefficientCochainEquiv_values, singularCochainIntegerCast_values]
  erw [TauCeti.cochainValuesEquiv_apply, TauCeti.cochainValuesEquiv_apply]
  rfl

/-- The comparison intertwines coefficient reduction on the actual cohomology groups. -/
theorem integralCoefficientCast_cohomology_comparison (n : ℕ)
    (a : singularModuleCohomology ℤ n X) :
    integralChainsCoefficientCohomologyEquiv k X n
      (HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap
          ℤ (integralCoefficientCast k)) n a) =
      singularCohomologyIntegerCast k X n a := by
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (integralCoefficientCast_cochain_comparison k X)
  rw [HomologicalComplex.homologyMap_comp] at h
  exact congrArg
    ((homologyRestrictIntegerIso k ((TopCat.of X).singularCochainComplex
      (ModuleCat.of k k) k (ModuleCat.of k k)) n).hom)
    (ConcreteCategory.congr_hom h a)

/-- The universal coefficient map in degree `n+1` is an isomorphism if the preceding
integral homology object is projective; no conditions on other degrees are required. -/
theorem singularKronecker_bijective_of_previous_projective
    {R : Type} [CommRing R] [NoZeroDivisors R] [IsPrincipalIdealRing R]
    (Y : TopCat) (A B : ModuleCat.{0} R) [Module.Projective R A] (n : ℕ)
    [Projective (((singularHomologyFunctor (ModuleCat.{0} R) n).obj A).obj Y)] :
    Function.Bijective (Y.singularKronecker (R := A) (M := B) R (n + 1)) := by
  refine ⟨?_, Y.singularKronecker_surjective A B (n + 1)⟩
  rw [← LinearMap.ker_eq_bot,
    (Y.exact_singularExtToCohomology_singularKronecker A B n).linearMap_ker_eq,
    LinearMap.range_eq_bot]
  exact LinearMap.ext fun e => by
    rw [Abelian.Ext.eq_zero_of_projective e, map_zero, LinearMap.zero_apply]

end Smoothability
