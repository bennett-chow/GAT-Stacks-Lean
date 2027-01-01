import Continuation.SignatureRealCoefficients.All
import Smoothability.Realization.ProjectivePlane
import Smoothability.Topology.IntegralRankOneEvaluation

/-! The original double-cap intersection pairing and the inverse of coefficient change. -/
noncomputable section
open AlgebraicTopology CategoryTheory TensorProduct
open DifferentialGeometry.Topology IndexTheory.Donaldson IndexTheory.DeRham
open IndexTheory IndexTheory.SpinCIndex IndexTheory.SpinCIndex.IntegralRealSingularComparison
open scoped Simplicial TensorProduct

example {X : Type*} [TopologicalSpace X] (a b : IntegralH2 X)
    (u : integralSingularHomology 4 X) :
    RealDualCohomology.evaluation ((integralSingularChains X).sc 2)
      (realDualSingularEquiv.symm (integralRealSingularMap (1 ⊗ₜ[ℤ] b)))
      (integralSingularCohomologyCapProduct 2 2 a u) = (intersectionForm u a b : ℝ) := by
  rw [integralRealSingularMap_tmul_evaluation, one_mul]
  rfl

example {X : Type*} [TopologicalSpace X] [Module.Finite ℤ (integralSingularHomology 2 X)]
    (h₁ : ∀ z : integralSingularHomology 1 X, z = 0) (r : ℝ) (a : IntegralH2 X) :
    (integralRealSingularEquivOfH1Zero h₁).symm (integralRealSingularMap (r ⊗ₜ[ℤ] a)) =
      r ⊗ₜ[ℤ] a :=
  (integralRealSingularEquivOfH1Zero h₁).symm_apply_apply _

open Smoothability Smoothability.Realization in
example :
    let e := projectivePlaneHomologyTwoEquiv
    let a := (integralEvaluationCoordinate ProjectivePlane e).symm 1
    RealDualCohomology.evaluation ((integralSingularChains ProjectivePlane).sc 2)
      (realDualSingularEquiv.symm (integralRealSingularMap (1 ⊗ₜ[ℤ] a))) (e.symm 1) = 1 := by
  dsimp only
  rw [integralRealSingularMap_tmul_evaluation, one_mul, ← integralEvaluationCoordinate_apply,
    LinearEquiv.apply_symm_apply, Int.cast_one]
