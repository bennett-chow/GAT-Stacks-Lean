import Continuation.DeterminantComparison.Donor.IntegralRealSingularComparison
import IndexTheory.Donaldson.IntegralFiniteGeneration
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree

/-! Real coefficients in ordinary singular degree two, with literal cap evaluation. -/
noncomputable section
open CategoryTheory AlgebraicTopology TensorProduct
open DifferentialGeometry.Topology IndexTheory.Donaldson IndexTheory.DeRham
open scoped Simplicial TensorProduct

namespace IndexTheory.SpinCIndex.IntegralRealSingularComparison
open IntegralRealCochainMap
universe u
variable {X : Type u} [TopologicalSpace X]

private def finiteIntegralDualEquiv (M : Type*) [AddCommGroup M] [Module ℤ M]
    [Module.Finite ℤ M] : ℝ ⊗[ℤ] (M →ₗ[ℤ] ℤ) ≃ₗ[ℝ] (M →ₗ[ℤ] ℝ) := by
  let : Module.FinitePresentation ℤ M := Module.finitePresentation_of_finite ℤ M
  exact (Module.FinitePresentation.isBaseChange_map ℤ M ℤ ℝ).equiv |>.trans
    (LinearEquiv.arrowCongr (LinearEquiv.refl ℝ (ℝ ⊗[ℤ] M))
      (AlgebraTensorModule.rid ℤ ℝ ℝ)) |>.trans
    (LinearMap.liftBaseChangeEquiv ℝ).symm

/-- Ordinary coefficient change takes an integral degree-two class to its actual cap
evaluation with the integer value embedded in the reals. This holds on every space. -/
theorem integralRealSingularMap_tmul_evaluation (r : ℝ) (a : IntegralH2 X)
    (z : integralSingularHomology 2 X) :
    RealDualCohomology.evaluation ((integralSingularChains X).sc 2)
        (realDualSingularEquiv.symm (integralRealSingularMap (r ⊗ₜ[ℤ] a))) z =
      r * (capEvaluation 2 a z : ℝ) := by
  change RealDualCohomology.evaluation ((integralSingularChains X).sc 2)
      (realDualSingularEquiv.symm (realDualSingularEquiv
        (realifiedCoefficientTwo (r ⊗ₜ[ℤ] a)))) z = _
  rw [LinearEquiv.symm_apply_apply, realifiedCoefficientTwo_tmul, map_smul]
  change r * RealDualCohomology.evaluation ((integralSingularChains X).sc 2)
      (realCoefficientMapTwo a) z = _
  rw [realCoefficientMapTwo_evaluation]

section
variable [Module.Finite ℤ (integralSingularHomology 2 X)]

private def realifiedEvaluation (h₁ : ∀ z : integralSingularHomology 1 X, z = 0) :
    ℝ ⊗[ℤ] IntegralH2 X ≃ₗ[ℝ] (integralSingularHomology 2 X →ₗ[ℤ] ℝ) :=
  ((integralEvaluationTwoEquivOfH1Zero h₁).baseChange ℤ ℝ _ _).trans
    (finiteIntegralDualEquiv (integralSingularHomology 2 X))

private theorem realifiedEvaluation_tmul (h₁ : ∀ z : integralSingularHomology 1 X, z = 0)
    (r : ℝ) (a : IntegralH2 X) (z : integralSingularHomology 2 X) :
    realifiedEvaluation h₁ (r ⊗ₜ[ℤ] a) z = r * (capEvaluation 2 a z : ℝ) := by
  simp [realifiedEvaluation, finiteIntegralDualEquiv, LinearEquiv.arrowCongr,
    IsBaseChange.equiv_tmul]

/-- For a space with vanishing integral H₁ and finitely generated integral H₂, the
original real coefficient map in degree two is bijective. -/
theorem integralRealSingularMap_bijective_of_homology_one_zero
    (h₁ : ∀ z : integralSingularHomology 1 X, z = 0) :
    Function.Bijective (integralRealSingularMap (X := X)) := by
  let U := realDualSingularEquiv.symm.trans (RealDualCohomology.evaluationEquiv
    ((integralSingularChains X).sc 2))
  have he : U.toLinearMap.comp integralRealSingularMap = (realifiedEvaluation h₁).toLinearMap := by
    apply AlgebraTensorModule.ext
    intro r a
    apply LinearMap.ext
    intro z
    exact (integralRealSingularMap_tmul_evaluation r a z).trans
      (realifiedEvaluation_tmul h₁ r a z).symm
  have hb : Function.Bijective (U.toLinearMap.comp integralRealSingularMap) := by
    rw [he]
    exact (realifiedEvaluation h₁).bijective
  exact Function.Bijective.of_comp_left (f := U) (g := integralRealSingularMap) hb U.injective

/-- Scalar extension identifies integral H² with ordinary real singular cohomology,
through the original coefficient map. -/
def integralRealSingularEquivOfH1Zero (h₁ : ∀ z : integralSingularHomology 1 X, z = 0) :
    ℝ ⊗[ℤ] IntegralH2 X ≃ₗ[ℝ] ssetCohomology (TopCat.toSSet.obj (TopCat.of X)) 2 :=
  LinearEquiv.ofBijective integralRealSingularMap
    (integralRealSingularMap_bijective_of_homology_one_zero h₁)

/-- The forward action is independent of the proof of vanishing H₁. -/
@[simp] theorem integralRealSingularEquivOfH1Zero_apply
    (h₁ : ∀ z : integralSingularHomology 1 X, z = 0) (a : ℝ ⊗[ℤ] IntegralH2 X) :
    integralRealSingularEquivOfH1Zero h₁ a = integralRealSingularMap a := rfl

end

/-- A supplied original fundamental class on a closed simply connected topological
four-manifold gives the required finite generation, without a differentiability premise. -/
theorem integralRealSingularMap_bijective_of_simplyConnected_four
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    [SimplyConnectedSpace M] (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    Function.Bijective (integralRealSingularMap (X := M)) := by
  let := integralHomologyTwo_finite u hu
  exact integralRealSingularMap_bijective_of_homology_one_zero integralHomology_one_eq_zero

end IndexTheory.SpinCIndex.IntegralRealSingularComparison
