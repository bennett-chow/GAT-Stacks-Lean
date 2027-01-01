/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Bounds.SectionalToRiemann

/-! # Sectional bounds with explicit coordinate metric comparison

Only the two direction slots are converted to coordinate norms. The curvature
operator's input and output retain the actual metric. This is the conversion
needed before applying the radial-coframe estimate on an exponential chart.
-/

noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry
open Curvature Connection Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An upper quadratic metric comparison converts actual sectional pinching to
an operator estimate with two coordinate direction norms. -/
theorem sqrt_inner_riemannOp_le_of_sectional_coordinate_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (p : E) {K C : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hsec : ∀ v w : TangentSpace 𝓘(ℝ, E) p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K)
    (hmetric : ∀ X : E, g.inner p ((NormedSpace.fromTangentSpace p).symm X)
      ((NormedSpace.fromTangentSpace p).symm X) ≤ C * ‖X‖ ^ 2)
    (X Y : E) (z : TangentSpace 𝓘(ℝ, E) p) :
    let R := riemannOp (LeviCivita g) p ((NormedSpace.fromTangentSpace p).symm X)
      ((NormedSpace.fromTangentSpace p).symm Y) z
    Real.sqrt (g.inner p R R) ≤ 18 * C * K * ‖X‖ * ‖Y‖ * Real.sqrt (g.inner p z z) := by
  have hm (v : E) : Real.sqrt (g.inner p ((NormedSpace.fromTangentSpace p).symm v)
      ((NormedSpace.fromTangentSpace p).symm v)) ≤ Real.sqrt C * ‖v‖ := by
    simpa only [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg v)] using
      Real.sqrt_le_sqrt (hmetric v)
  have h := sqrt_inner_riemannOp_le_of_sectional_bound g p hK hsec
    ((NormedSpace.fromTangentSpace p).symm X) ((NormedSpace.fromTangentSpace p).symm Y) z
  refine h.trans ?_
  calc
    _ ≤ 18 * K * (Real.sqrt C * ‖X‖) * (Real.sqrt C * ‖Y‖) * Real.sqrt (g.inner p z z) :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left (hm X) (by positivity)) (hm Y)
        (Real.sqrt_nonneg _) (by positivity)) (Real.sqrt_nonneg _)
    _ = 18 * (Real.sqrt C) ^ 2 * K * ‖X‖ * ‖Y‖ * Real.sqrt (g.inner p z z) := by ring
    _ = _ := by rw [Real.sq_sqrt hC]

end DifferentialGeometry.Geometry
