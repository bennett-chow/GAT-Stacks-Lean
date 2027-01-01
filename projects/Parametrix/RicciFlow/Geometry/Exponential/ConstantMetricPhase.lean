/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Convergence

/-! # The actual phase curves of a constant metric -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped ContDiff
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ContinuousDualEquiv E]

/-- The metric spray of a constant coefficient form is the free geodesic spray. -/
theorem metricSpray_const (B : E →L[ℝ] E →L[ℝ] ℝ) (z : E × E) :
    MetricKoszul.metricSpray (fun _ : E => B) z = (z.2, 0) := by
  simp [MetricKoszul.metricSpray, MetricKoszul.raisedKoszulOp_apply, MetricKoszul.koszulCov]

/-- Free straight-line phases solve the actual constant-metric spray equation. -/
theorem isIntegralCurveOn_metricSpray_const (B : E →L[ℝ] E →L[ℝ] ℝ)
    (z : E × E) (J : Set ℝ) :
    IsIntegralCurveOn (fun t : ℝ => (z.1 + t • z.2, z.2))
      (fun _ => MetricKoszul.metricSpray (fun _ : E => B)) J := by
  intro t _
  simp only [metricSpray_const]
  have h := ((hasDerivAt_const t z.1).add
    ((hasDerivAt_id t).smul_const z.2)).prodMk (hasDerivAt_const t z.2)
  simpa using h.hasDerivWithinAt (s := J)

end RicciFlow.Geometry.Exponential
