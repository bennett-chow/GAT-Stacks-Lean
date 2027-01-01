import IndexTheory.Topology.LinearModelOrientation
import IndexTheory.Integration.TopFormChangeVariables
import Mathlib.Analysis.Normed.MulAction

/-! # Top-form integrals under positive scalar dilation -/
noncomputable section
open Set Manifold Module MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {n : ℕ}

/-- Positive scalar dilation transports a top-form integral to the actual
rescaled closed ball, independently of the metrics used for integration. -/
theorem integralTopFormOn_pullback_pos_smul
    (q g : SmoothRiemannianMetric 𝓘(ℝ,E) E)
    (o : Orientation ℝ E (Fin n)) (hdim : finrank ℝ E = n)
    {r : ℝ} (hr : 0 < r) (β : DifferentialForm 𝓘(ℝ,E) E n) (p : E) (R : ℝ) :
    let D := (LinearEquiv.smulOfNeZero ℝ E r hr.ne').toContinuousLinearEquiv.toDiffeomorph
    integralTopFormOn q (ManifoldOrientation.modelSpace o hdim)
      (DifferentialForm.pullback D D.contMDiff β) (Metric.closedBall p R) =
    integralTopFormOn g (ManifoldOrientation.modelSpace o hdim) β
      (Metric.closedBall (r • p) (r * R)) := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let D := (LinearEquiv.smulOfNeZero ℝ E r hr.ne').toContinuousLinearEquiv.toDiffeomorph
  have hD := LinearEquiv.smulOfNeZero_toDiffeomorph_preservesOrientation o hdim hr
  have h := integralTopFormOn_pullback q g D
    (ManifoldOrientation.modelSpace o hdim) (ManifoldOrientation.modelSpace o hdim)
    hD β (s := Metric.closedBall p R) Metric.isClosed_closedBall.measurableSet
  have himage : D '' Metric.closedBall p R = Metric.closedBall (r • p) (r * R) := by
    change (fun x : E => r • x) '' Metric.closedBall p R = _
    simpa only [Real.norm_eq_abs,abs_of_pos hr] using Metric.smul_image_closedBall hr.ne' p R
  rw [himage] at h
  exact h

/-- The unit-ball integral of a positively dilated top form equals its integral
on the radius-`r` ball, with the same constant model orientation. -/
theorem integralTopFormOn_pullback_pos_smul_unitBall
    (q g : SmoothRiemannianMetric 𝓘(ℝ,E) E)
    (o : Orientation ℝ E (Fin n)) (hdim : finrank ℝ E = n)
    {r : ℝ} (hr : 0 < r) (β : DifferentialForm 𝓘(ℝ,E) E n) :
    let D := (LinearEquiv.smulOfNeZero ℝ E r hr.ne').toContinuousLinearEquiv.toDiffeomorph
    integralTopFormOn q (ManifoldOrientation.modelSpace o hdim)
      (DifferentialForm.pullback D D.contMDiff β) (Metric.closedBall (0 : E) 1) =
    integralTopFormOn g (ManifoldOrientation.modelSpace o hdim) β (Metric.closedBall 0 r) := by
  simpa only [smul_zero,mul_one] using
    integralTopFormOn_pullback_pos_smul q g o hdim hr β (0 : E) 1

end IndexTheory
