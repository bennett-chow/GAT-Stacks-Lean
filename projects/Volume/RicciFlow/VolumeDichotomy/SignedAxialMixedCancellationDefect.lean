/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationRemainder
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Actual lower-trace derivatives expressed through D0 -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual derivative of b in any unit direction is bounded by |D0|
and the true derivative of w. No derivative estimate is assumed. -/
theorem axial_mixed_lower_directional_defect_bound (g : SmoothRiemannianMetric I M)
    (w b : C^∞⟮I, M; ℝ⟯) (x : M) (V : TangentSpace I x)
    (hV : g.inner x V V = 1) :
    |mvfderiv I b x V| ≤
      Real.sqrt (g.inner x (axialMixedDefectGradient g w b x)
        (axialMixedDefectGradient g w b x)) + |b x/w x| *|mvfderiv I w x V| := by
  have he : mvfderiv I b x V = g.inner x (axialMixedDefectGradient g w b x) V +
      (b x/w x)*mvfderiv I w x V := by
    rw [axial_mixed_defect_gradient_pairing]
    ring
  rw [he]
  have hc := axial_mixed_defect_pairing_abs_le g w b x V
  rw [hV, Real.sqrt_one, mul_one] at hc
  exact (abs_add_le _ _).trans (add_le_add hc (by rw [abs_mul]))

/-- The full actual gradient satisfies the precise estimate used in signed-ray:
|db|≤|D0|+|b/w||dw|. This holds without a lower eigenbasis or simplicity. -/
theorem axial_mixed_lower_gradient_defect_bound (g : SmoothRiemannianMetric I M)
    (w b : C^∞⟮I, M; ℝ⟯) (x : M) :
    Real.sqrt (normGradSqFun g b x) ≤
      Real.sqrt (g.inner x (axialMixedDefectGradient g w b x)
        (axialMixedDefectGradient g w b x)) +
      |b x/w x| *Real.sqrt (normGradSqFun g w x) := by
  have he : gradFun g b x = axialMixedDefectGradient g w b x + (b x/w x) • gradFun g w x := by
    unfold axialMixedDefectGradient
    module
  change Real.sqrt (g.inner x (gradFun g b x) (gradFun g b x)) ≤ _
  rw [he]
  exact (sqrt_inner_add_le g x _ _).trans (by
    rw [sqrt_inner_smul]
    rfl)

end RicciFlow.VolumeDichotomy
