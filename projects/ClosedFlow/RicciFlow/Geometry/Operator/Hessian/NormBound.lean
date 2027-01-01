/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic

/-!
# Actual Levi-Civita Hessian norm controls directional values
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open Bundle Manifold
open scoped Manifold ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
lemma abs_hessFun_apply_self_le_norm (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) (v : TangentSpace I x) :
    |hessFun g f x v v| ≤
      Real.sqrt (normSq0S g x 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf x)) *
        g.inner x v v := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hb := abs_apply_le_norm0S g x 2
    (hessianSec (metricCov g) (metricCov_smooth g) f hf x) (vec2 v v)
  rw [hessianSec_metricCov_eq_hessFun g hf] at hb
  simpa only [Fin.prod_univ_two, vec2, ite_self, Real.mul_self_sqrt
    (Riemannian.Exponential.gInner_self_nonneg g x v)] using hb
end DifferentialGeometry.Geometry.Operator
