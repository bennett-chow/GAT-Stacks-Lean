/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
/-! # Directional derivative of the squared gradient norm

The Levi-Civita metric-compatibility identity identifies the derivative with
contraction of the actual Hessian tensor. No extension in time is used.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Directional derivative of the actual squared gradient norm. -/
theorem mvfderiv_gradient_norm_sq (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => g.inner y (gradientFun g f y) (gradientFun g f y)) x v =
      2 * hessTensorAt g f x (vec2 v (gradientFun g f x)) := by
  rw [hessTensorAt_apply, hessFun_eq_cov_grad g hf]
  have h := IsMetricCompatible.mvfderiv_inner
    (leviCivitaConnectionOfMetric_isMetricCompatible g) v
    (gradientFun_mdiffAt g hf x) (gradientFun_mdiffAt g hf x)
  rw [g.symm x (gradientFun g f x)] at h
  simp_rw [← gradient_eq_gradFun]
  simpa only [two_mul, LeviCivita_eq_leviCivitaConnectionOfMetric] using h
end DifferentialGeometry.Geometry.Operator
