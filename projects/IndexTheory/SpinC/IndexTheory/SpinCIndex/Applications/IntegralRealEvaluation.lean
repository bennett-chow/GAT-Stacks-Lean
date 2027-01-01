import IndexTheory.SpinCIndex.Applications.IntegralEvaluationTorsion
import IndexTheory.SpinCIndex.Applications.RealTorsionBaseChange
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Natural realification of the original integral evaluation map

Finite generation of actual integral H1 makes the kernel torsion; real
scalar extension therefore makes Pro's original evaluation bijective.
Finite generation of actual integral H2 then identifies the target with
real-valued homomorphisms on that same homology. The pure-tensor formula
and naturality specify the map, without choosing a basis or UCT splitting.

This is an evaluation comparison, not yet an identification with actual
real singular or smooth de Rham cohomology. It does not construct a Chern
class, choose a fundamental class or calibrate analytic orientation.
-/

noncomputable section
open TensorProduct DifferentialGeometry.Topology IndexTheory.Donaldson
namespace IndexTheory.SpinCIndex.IntegralRealEvaluation
universe u
variable {X : Type u} [TopologicalSpace X]

/-- The realification of original integral evaluation is bijective. -/
theorem realifiedEvaluationTwo_bijective
    [Module.Finite ℤ (integralSingularHomology 1 X)] :
    Function.Bijective ((capEvaluationLinearMap (X := X) 2).baseChange ℝ) := by
  refine ⟨RealTorsionBaseChange.injective_of_kernel_torsion _
    IntegralEvaluationTorsion.evaluation_two_kernel_torsion, ?_⟩
  exact LinearMap.lTensor_surjective ℝ (capEvaluation_surjective 2)

private def finiteIntegralDualEquiv (M : Type*) [AddCommGroup M] [Module ℤ M]
    [Module.Finite ℤ M] : ℝ ⊗[ℤ] (M →ₗ[ℤ] ℤ) ≃ₗ[ℝ] (M →ₗ[ℤ] ℝ) := by
  let : Module.FinitePresentation ℤ M := Module.finitePresentation_of_finite ℤ M
  exact (Module.FinitePresentation.isBaseChange_map ℤ M ℤ ℝ).equiv |>.trans
    (LinearEquiv.arrowCongr (LinearEquiv.refl ℝ (ℝ ⊗[ℤ] M))
      (AlgebraTensorModule.rid ℤ ℝ ℝ)) |>.trans
    (LinearMap.liftBaseChangeEquiv ℝ).symm

variable [Module.Finite ℤ (integralSingularHomology 1 X)]
    [Module.Finite ℤ (integralSingularHomology 2 X)]

/-- Natural evaluation into real-valued homomorphisms on original integral H2. -/
def realifiedEvaluationTwoEquiv :
    ℝ ⊗[ℤ] IntegralH2 X ≃ₗ[ℝ] (integralSingularHomology 2 X →ₗ[ℤ] ℝ) :=
  (LinearEquiv.ofBijective ((capEvaluationLinearMap 2).baseChange ℝ)
    realifiedEvaluationTwo_bijective).trans
      (finiteIntegralDualEquiv (integralSingularHomology 2 X))

/-- The comparison has the original cap-evaluation formula on pure tensors. -/
theorem realifiedEvaluationTwoEquiv_tmul (r : ℝ) (a : IntegralH2 X)
    (z : integralSingularHomology 2 X) :
    realifiedEvaluationTwoEquiv (r ⊗ₜ[ℤ] a) z = r * (capEvaluation 2 a z : ℝ) := by
  simp [realifiedEvaluationTwoEquiv, finiteIntegralDualEquiv,
    LinearEquiv.arrowCongr, IsBaseChange.equiv_tmul]

/-- The comparison commutes with the supplied continuous map. -/
theorem realifiedEvaluationTwoEquiv_natural
    {Y : Type u} [TopologicalSpace Y]
    [Module.Finite ℤ (integralSingularHomology 1 Y)]
    [Module.Finite ℤ (integralSingularHomology 2 Y)]
    (f : C(X, Y)) (t : ℝ ⊗[ℤ] IntegralH2 Y) (z : integralSingularHomology 2 X) :
    realifiedEvaluationTwoEquiv ((integralSingularCohomologyMap 2 f).baseChange ℝ t) z =
      realifiedEvaluationTwoEquiv t (integralSingularHomologyMap 2 f z) := by
  induction t using TensorProduct.inductionOn with
  | tmul r a => simp [realifiedEvaluationTwoEquiv_tmul, capEvaluation_natural]
  | add a b ha hb => simp_all

end IndexTheory.SpinCIndex.IntegralRealEvaluation
