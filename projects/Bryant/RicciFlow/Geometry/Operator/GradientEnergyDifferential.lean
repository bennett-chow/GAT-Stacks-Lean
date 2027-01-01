/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-!
# Differential of the actual squared gradient norm

Metric compatibility and the actual Hessian give the differential of the
squared norm of the metric gradient.
-/

noncomputable section
open scoped Manifold ContDiff
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Differentiate the actual squared gradient norm using the actual metric Hessian. -/
theorem mvfderiv_normGradSqFun (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) (v : TangentSpace I x) :
    mvfderiv I (normGradSqFun g f) x v =
      2 * hessFun g f x v (gradientFun g f x) := by
  let G := gradientFun g f
  have hG : MDifferentiableAt I I.tangent
      (fun y => TotalSpace.mk' E y (G y)) x :=
    (gradientFun_smooth g f.contMDiff).mdifferentiableAt (by simp)
  have h := (LeviCivita_isMetricCompatible g).mvfderiv_inner v hG hG
  have heq : (fun y => gradFun g f y) = G := by funext y; rfl
  rw [hessFun_eq_cov_grad g f.contMDiff, heq]
  change mvfderiv I (fun y => g.inner y (G y) (G y)) x v = _
  rw [h, g.symm x (G x)]
  change _ = 2 * g.inner x (LeviCivita g G x v) (G x)
  ring

end DifferentialGeometry.Geometry.Operator
