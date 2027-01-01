/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RadialOriginDistance
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Actual origin balls and metric scaling for filled radial metrics

The exact origin-distance producer discharges the hypothesis of the independently
checked scaling reconnaissance. Real ball radii must be nonnegative because the
intrinsic API uses `ENNReal.ofReal`.
-/
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Actual origin balls are Euclidean balls for nonnegative radii. -/
theorem radialOriginMetric_closedBall_origin (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    riemannianClosedBallOf (radialOriginMetric A hA h0 hne) (0 : E) R =
      Metric.closedBall (0 : E) R := by
  ext x
  change riemannianEDistOf _ 0 x ≤ ENNReal.ofReal R ↔ dist x 0 ≤ R
  rw [radialOriginMetric_edist_origin, dist_zero_right]
  exact ENNReal.ofReal_le_ofReal_iff hR

/-- Multiplying the actual metric by a positive constant scales distance by its square root. -/
theorem radialOriginMetric_scaled_edist_origin (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0)
    (c : ℝ) (hc : 0 < c) (x : E) :
    riemannianEDistOf (scaleMetric c hc (radialOriginMetric A hA h0 hne)) 0 x =
      ENNReal.ofReal (Real.sqrt c * ‖x‖) := by
  rw [edistOf_scale, radialOriginMetric_edist_origin,
    ENNReal.ofReal_mul (Real.sqrt_nonneg c)]

/-- A fixed scaled-metric radius corresponds to Euclidean radius divided by the square root. -/
theorem radialOriginMetric_scaled_closedBall_origin (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0)
    (c : ℝ) (hc : 0 < c) {R : ℝ} (hR : 0 ≤ R) :
    riemannianClosedBallOf (scaleMetric c hc (radialOriginMetric A hA h0 hne)) (0 : E) R =
      Metric.closedBall (0 : E) (R / Real.sqrt c) := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hr : 0 ≤ R / Real.sqrt c := div_nonneg hR hs.le
  have hh := riemannianClosedBallOf_scaleMetric c hc
    (radialOriginMetric A hA h0 hne (E := E)) 0 (R / Real.sqrt c)
  rw [radialOriginMetric_closedBall_origin A hA h0 hne hr] at hh
  simpa only [mul_div_cancel₀ R (ne_of_gt hs)] using hh

end DifferentialGeometry.Geometry.Riemannian
