import Continuation.DiracGaugeTransform.All
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A nonconstant frame, its inverse, and the radial curvature formula consume the public API. -/
noncomputable section
open DifferentialGeometry.Geometry.Connection Filter
open scoped Topology ContDiff
namespace DiracGaugeTransformConsumer

private def expGauge (x : ℝ) : ℝ ≃L[ℝ] ℝ :=
  { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ (Real.exp x) (Real.exp_ne_zero x)
    continuous_toFun := continuous_const.smul continuous_id
    continuous_invFun := continuous_const.smul continuous_id }

example : gaugeTransformConnectionForm (fun _ : ℝ => 0) expGauge 0 1 1 = 1 := by
  have hd : fderiv ℝ (fun y => (expGauge y).toContinuousLinearMap) 0 1 1 = 1 := by
    change fderiv ℝ (fun y => Real.exp y • ContinuousLinearMap.id ℝ ℝ) 0 1 1 = 1
    rw [((Real.hasDerivAt_exp 0).smul_const (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt.fderiv]
    simp
  rw [gaugeTransformConnectionForm_apply, hd]
  change (Real.exp 0)⁻¹ * (1 + 0) = 1
  norm_num

variable {V E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

example (A : V → V →L[ℝ] F →L[ℝ] F) {P : V → E ≃L[ℝ] F} {x : V}
    (hP : DifferentiableAt ℝ (fun y => (P y).toContinuousLinearMap) x) :
    gaugeTransformConnectionForm (gaugeTransformConnectionForm A P)
      (fun y => (P y).symm) x = A x :=
  gaugeTransformConnectionForm_symm A hP

example {A : V → V →L[ℝ] F →L[ℝ] F} {P : V → E ≃L[ℝ] F}
    (hA : DifferentiableAt ℝ A 0)
    (hP : ContDiffAt ℝ 2 (fun y => (P y).toContinuousLinearMap) 0)
    (hpar : ∀ᶠ x in 𝓝 (0 : V),
      ∀ u : E, connectionFormCovDeriv A (fun y => P y u) x x = 0)
    (X Y : V) (u : E) :
    fderiv ℝ (gaugeTransformConnectionForm A P) 0 X Y u =
      (1 / 2 : ℝ) • (P 0).symm (connectionFormCurvature A 0 X Y (P 0 u)) :=
  fderiv_gaugeTransformConnectionForm_of_radial_parallel hA hP hpar X Y u

example {A : V → V →L[ℝ] F →L[ℝ] F} {P : V → E ≃L[ℝ] F} {x : V} {n : ℕ∞ω}
    (hA : ContDiffAt ℝ n A x)
    (hP : ContDiffAt ℝ (n + 1) (fun y => (P y).toContinuousLinearMap) x) :
    ContDiffAt ℝ n (gaugeTransformConnectionForm A P) x :=
  contDiffAt_gaugeTransformConnectionForm hA hP

end DiracGaugeTransformConsumer
