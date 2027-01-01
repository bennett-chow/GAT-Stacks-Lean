/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralChainsCoefficientReduction

/-! # Ring-valued evaluation on the original integral homology -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability

local instance integralCoefficientEvaluationLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable (k : Type) [CommRing k] (X : Type) [TopologicalSpace X]

/-- Evaluate actual ring-valued cohomology on integral singular homology. -/
@[expose] def integralCoefficientEvaluation (n : ℕ) :
    singularModuleCohomology k n X →ₗ[ℤ] (singularModuleHomology ℤ n X →ₗ[ℤ] k) :=
  intLinearMapOfAdd
    (((ModuleCat.homLinearEquiv (R := ℤ) (S := ℤ)).toAddMonoidHom.comp
      ((TopCat.of X).singularKronecker (R := ModuleCat.of ℤ ℤ)
        (M := ModuleCat.of ℤ k) ℤ n).toAddMonoidHom).comp
      (integralChainsCoefficientCohomologyEquiv k X n).symm.toAddMonoidHom)

/-- The evaluation is the original integral-chain universal coefficient map. -/
theorem integralCoefficientEvaluation_comparison (n : ℕ)
    (a : (integralChainsCoefficientCochains k X).homology n) :
    integralCoefficientEvaluation k X n (integralChainsCoefficientCohomologyEquiv k X n a) =
      ((TopCat.of X).singularKronecker (R := ModuleCat.of ℤ ℤ)
        (M := ModuleCat.of ℤ k) ℤ n a).hom := by
  change (((TopCat.of X).singularKronecker (R := ModuleCat.of ℤ ℤ)
    (M := ModuleCat.of ℤ k) ℤ n)
    ((integralChainsCoefficientCohomologyEquiv k X n).symm
      (integralChainsCoefficientCohomologyEquiv k X n a))).hom = _
  rw [AddEquiv.symm_apply_apply]

/-- Reducing an integral class reduces all its actual integral homology evaluations. -/
theorem integralCoefficientEvaluation_integerCast (n : ℕ)
    (a : singularModuleCohomology ℤ n X) (c : singularModuleHomology ℤ n X) :
    integralCoefficientEvaluation k X n (singularCohomologyIntegerCast k X n a) c =
      (Int.castRingHom k) (singularModuleEvaluation ℤ n a c) := by
  rw [← integralCoefficientCast_cohomology_comparison, integralCoefficientEvaluation_comparison]
  have h := TauCeti.ChainComplex.kronecker_coefficient_naturality
    (k := ℤ) (X := (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ))
    (integralCoefficientCast k) n a
  simp only [singularModuleEvaluation, TopCat.singularKronecker_def]
  exact ConcreteCategory.congr_hom h c

/-- If preceding integral homology is projective, evaluation is bijective in the next degree. -/
theorem integralCoefficientEvaluation_bijective (n : ℕ)
    [Projective (singularModuleHomology ℤ n X)] :
    Function.Bijective (integralCoefficientEvaluation k X (n + 1)) := by
  exact (ModuleCat.homLinearEquiv (R := ℤ) (S := ℤ)).bijective.comp
    ((singularKronecker_bijective_of_previous_projective (TopCat.of X)
      (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ k) n).comp
        (integralChainsCoefficientCohomologyEquiv k X (n + 1)).symm.bijective)

/-- Under projectivity in the preceding degree, the actual coefficient evaluation is an
integral-linear isomorphism. -/
@[expose] def integralCoefficientEvaluationEquiv (n : ℕ)
    [Projective (singularModuleHomology ℤ n X)] :
    singularModuleCohomology k (n + 1) X ≃ₗ[ℤ]
      (singularModuleHomology ℤ (n + 1) X →ₗ[ℤ] k) :=
  LinearEquiv.ofBijective _ (integralCoefficientEvaluation_bijective k X n)

end Smoothability
