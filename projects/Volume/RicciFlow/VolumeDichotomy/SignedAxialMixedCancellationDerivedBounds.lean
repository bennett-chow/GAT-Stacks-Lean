/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationDefect

/-! # The db and n(b) estimates are derived from actual D0 -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Fixed-band bounds on the actual inverse top value and top gradient give
both lower-trace estimates from D0, with no estimate on a derivative of b
supplied as a hypothesis. -/
theorem axial_mixed_lower_derivatives_from_defect (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯)
    (x : M) (hn : g.inner x (n x) (n x) = 1) (C : ℝ)
    (hi : |(w x)⁻¹| ≤ C)
    (hig : |(w x)⁻¹| * Real.sqrt (normGradSqFun g w x) ≤ C) :
    let D := axialMixedDefectGradient g w b x
    let Y := Real.sqrt (g.inner x D D)
    Real.sqrt (normGradSqFun g b x) ≤ Y+C*|b x| ∧
      |mvfderiv I b x (n x)| ≤ Y+C*|b x| *|mvfderiv I w x (n x)| := by
  intro D Y
  have hr : |b x/w x| ≤ C*|b x| := by
    rw [div_eq_mul_inv,abs_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hi (abs_nonneg (b x))]
  have hrg : |b x/w x| * Real.sqrt (normGradSqFun g w x) ≤ C*|b x| := by
    rw [div_eq_mul_inv,abs_mul,mul_assoc]
    nlinarith only [mul_le_mul_of_nonneg_left hig (abs_nonneg (b x))]
  constructor
  · exact (axial_mixed_lower_gradient_defect_bound g w b x).trans (by linarith only [hrg])
  · have h := axial_mixed_lower_directional_defect_bound g w b x (n x) hn
    have hm := mul_le_mul_of_nonneg_right hr (abs_nonneg (mvfderiv I w x (n x)))
    exact h.trans (by linarith only [hm])

end RicciFlow.VolumeDichotomy
