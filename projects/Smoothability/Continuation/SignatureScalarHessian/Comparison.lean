import Continuation.SignatureScalarHessian.ScalarHessian
import Continuation.SignatureRadialHessian.AlongHessian

/-! Identification of the original cotangent Hessian with the actual Hom-bundle Hessian. -/
noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem hessian_trivial_eq_cotangentCov
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    (trivial I M ℝ).hessian cov f x = cotangentCov cov (mvfderiv I f) x := by
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% f) x :=
    (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) x).mpr hf
  have hcov : ContMDiffCovariantDerivative (trivial I M ℝ) ∞ := inferInstance
  have hD := (hcov.contMDiffAt (m := 1) hσ (by norm_num)).mdifferentiableAt (by simp)
  ext v w
  let W := FiberBundle.extend E w
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend ..
  have hWx : W x = w := by simp [W]
  have h := (trivial I M ℝ).hessian_apply cov hD hW v
  have hp := cotangentCov_dualPairing cov hD hW v
  simp only [trivial_apply, hWx] at h hp
  exact h.trans (sub_eq_of_eq_add hp)

end CovariantDerivative
