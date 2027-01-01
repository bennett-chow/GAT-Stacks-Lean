import IndexTheory.Index.DeterminantCurvatureVariation4
import IndexTheory.Index.SpinorQuadraticSmoothSection4
import IndexTheory.Index.SpinorDiracEnergy4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SpinorCurvaturePairing4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open Spin4 Spin4.IntrinsicCurvatureAction4 Spin4.QuadraticDescent4
open Spin4.QuadraticSmoothSection4 Spin4.VariationWeitzenbock4
open Spin4.BundleConnectionLaplacian4 Spin4.DeterminantCurvatureDescent4
open MetricComplexTwoForm4 MetricTwoFormRange4 MetricSelfDualProjection4
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology Matrix
private local instance fiberNormed : NormedAddCommGroup SpinorFiber :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 4)))
private local instance fiberInner : InnerProductSpace ℂ SpinorFiber :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 4)))
private local instance positiveNormed : NormedAddCommGroup positiveSpinors := inferInstance
private local instance positiveInner : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance positiveReal : NormedSpace ℝ positiveSpinors := inferInstance


/-- Exact real curvature pairing, in the unchanged exterior Hermitian model.
The coefficient four agrees with |q(psi)|^2=|psi|^4/8. -/
theorem positive_curvature_pairing (z : C6) (ψ : positiveSpinors) :
    (inner ℂ (positiveTwoFormActionCLM z.ofLp ψ) ψ).re =
      4 * (inner ℂ z (WithLp.toLp 2 (swQuadratic ψ))).re := by
  obtain ⟨h1,h2⟩ := (mem_positiveSpinors (ψ : SpinorFiber)).mp ψ.property
  change (inner ℂ (matrixAction (twoFormClifford z.ofLp) (ψ : SpinorFiber))
      (ψ : SpinorFiber)).re = _
  simp [twoFormClifford_eq, swQuadratic, swQuadraticReal, clifford,
    matrixAction, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_succ,
    PiLp.inner_apply, h1, h2, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

/-- The positive projection leaves its pairing with the genuine quadratic unchanged. -/
theorem projection_quadratic_pairing (z : C6) (ψ : positiveSpinors) :
    (inner ℂ (projection z) (WithLp.toLp 2 (swQuadratic ψ))).re =
      (inner ℂ z (WithLp.toLp 2 (swQuadratic ψ))).re := by
  simp [projection_apply,selfDualPart_apply,imaginaryPart_apply,
    starOperator_apply,swQuadratic,swQuadraticReal,PiLp.inner_apply,
    Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

/-- The original exterior Hermitian norm has the exact quadratic normalization. -/
theorem quadratic_norm_sq (ψ : positiveSpinors) :
    ‖WithLp.toLp 2 (swQuadratic ψ)‖ ^ 2 = ‖ψ‖ ^ 4 / 8 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h := swQuadraticReal_norm_sq ψ
  convert h using 1
  apply Finset.sum_congr rfl
  intro p _
  simp [swQuadratic]

/-- A pointwise residual estimate independent of the connection coefficient.
Only the scalar lower bound appears; the curvature residual is the actual
quadratic minus the existing imaginary self-dual projection. -/
theorem positive_residual_coercivity (z : C6) (ψ : positiveSpinors)
    (r S : ℝ) (hS : -S ≤ r) :
    ‖ψ‖ ^ 2 ≤
      2 * (r * ‖ψ‖ ^ 2 + (1/2 : ℝ) *
        (inner ℂ (positiveTwoFormActionCLM z.ofLp ψ) ψ).re) +
      (2*S+1)^2 + 2 * ‖WithLp.toLp 2 (swQuadratic ψ) - projection z‖ ^ 2 := by
  rw [positive_curvature_pairing, ← projection_quadratic_pairing]
  have hq := quadratic_norm_sq ψ
  have hr := norm_sub_sq (𝕜 := ℂ) (WithLp.toLp 2 (swQuadratic ψ)) (projection z)
  have hsym := inner_re_symm (𝕜 := ℂ) (WithLp.toLp 2 (swQuadratic ψ)) (projection z)
  change (inner ℂ (WithLp.toLp 2 (swQuadratic ψ)) (projection z)).re =
    (inner ℂ (projection z) (WithLp.toLp 2 (swQuadratic ψ))).re at hsym
  have hmul := mul_nonneg (show 0 ≤ r+S by linarith) (sq_nonneg ‖ψ‖)
  change _ = ‖WithLp.toLp 2 (swQuadratic ψ)‖ ^ 2 -
    2 * (inner ℂ (WithLp.toLp 2 (swQuadratic ψ)) (projection z)).re + ‖projection z‖ ^ 2 at hr
  nlinarith [sq_nonneg (‖ψ‖^2/2-(2*S+1)),sq_nonneg ‖projection z‖]

end IndexTheory.Index.SpinorCurvaturePairing4
#lint- only unusedArguments simpNF synTaut
