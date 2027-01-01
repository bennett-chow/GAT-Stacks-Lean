import Continuation.DeterminantCurvature.Chart.LocalCurvature
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Change of frame for the original connection-form derivative. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {V E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The connection form after the genuine fiberwise change of frame `P`. -/
def gaugeTransformConnectionForm (A : V → V →L[ℝ] F →L[ℝ] F)
    (P : V → E ≃L[ℝ] F) (x : V) : V →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E F E (P x).symm.toContinuousLinearMap).comp
    (fderiv ℝ (fun y => (P y).toContinuousLinearMap) x +
      ((ContinuousLinearMap.compL ℝ E F F).flip (P x).toContinuousLinearMap).comp (A x))

/-- The gauge transform uses the derivative of the actual frame and its actual inverse. -/
@[simp] theorem gaugeTransformConnectionForm_apply
    (A : V → V →L[ℝ] F →L[ℝ] F) (P : V → E ≃L[ℝ] F) (x X : V) (u : E) :
    gaugeTransformConnectionForm A P x X u = (P x).symm
      (fderiv ℝ (fun y => (P y).toContinuousLinearMap) x X u + A x X (P x u)) := rfl

/-- The original covariant derivative intertwines under a differentiable change of frame. -/
theorem connectionFormCovDeriv_gaugeTransform
    {A : V → V →L[ℝ] F →L[ℝ] F} {P : V → E ≃L[ℝ] F} {s : V → E} {x : V}
    (hP : DifferentiableAt ℝ (fun y => (P y).toContinuousLinearMap) x)
    (hs : DifferentiableAt ℝ s x) (X : V) :
    connectionFormCovDeriv (gaugeTransformConnectionForm A P) s X x =
      (P x).symm (connectionFormCovDeriv A (fun y => P y (s y)) X x) := by
  have hd := (hP.hasFDerivAt.clm_apply hs.hasFDerivAt).fderiv
  have hdX : fderiv ℝ (fun y => P y (s y)) x X =
      P x (fderiv ℝ s x X) + fderiv ℝ (fun y => (P y).toContinuousLinearMap) x X
        (s x) := by
    change fderiv ℝ (fun y => (P y).toContinuousLinearMap (s y)) x X = _
    rw [hd]
    rfl
  rw [connectionFormCovDeriv, gaugeTransformConnectionForm_apply,
    connectionFormCovDeriv, hdX]
  simp only [map_add, ContinuousLinearEquiv.symm_apply_apply]
  abel

end DifferentialGeometry.Geometry.Connection
