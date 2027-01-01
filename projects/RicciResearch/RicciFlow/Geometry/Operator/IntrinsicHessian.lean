/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
/-!
# The canonical Hessian tensor and its smooth section

The unbundled tensor requires no global smoothness witness in its type. On
smooth functions it agrees with the actual Levi-Civita Hessian section. This
lets integral identities mention Hessians without prescribing values or
smooth extensions beyond the open time interval where the PDE is imposed.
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

/-- The canonical unbundled Hessian equals the smooth Levi-Civita Hessian section. -/
theorem hessianSec_eq_hessTensorAt (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    hessianSec (metricCov g) (metricCov_smooth g) f hf x = hessTensorAt g f x := by
  ext V
  have hv : vec2 (V 0) (V 1) = V := by
    ext i
    fin_cases i <;> simp [vec2]
  rw [← hv, hessTensorAt_apply,
    hessSec_inner_cov (I := I) (cov := metricCov g) (metricCov_smooth g) g
      (leviCivitaConnectionOfMetric_isMetricCompatible g) f hf x (V 0) (V 1),
    hessFun_eq_cov_grad g hf x (V 0) (V 1)]
  rfl
end DifferentialGeometry.Geometry.Operator
