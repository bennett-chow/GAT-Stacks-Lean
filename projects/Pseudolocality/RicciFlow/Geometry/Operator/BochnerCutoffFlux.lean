/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GradientEnergyDifferential
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # Intrinsic cutoff flux for Bochner energy -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The actual differential of the gradient square is bounded by the intrinsic
Hessian and gradient norms. The tangent vector is arbitrary. -/
theorem abs_mvfderiv_normGradSq_le
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) (v : TangentSpace I x) :
    |mvfderiv I (normGradSqFun g f) x v| ≤
      2 * Real.sqrt (normSq0S g x 2
        (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x)) *
      Real.sqrt (normGradSqFun g f x) * Real.sqrt (g.inner x v v) := by
  classical
  obtain ⟨e, he⟩ := exists_orthonormal_basis g x
  have hh := abs_apply_le_sqrt_normSq0S g x 2 e he
    (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x)
    (vec2 v (gradientFun g f x))
  rw [hessianSec_metricCov_eq_hessFun g f.contMDiff] at hh
  rw [Fin.prod_univ_two] at hh
  change |hessFun g f x v (gradientFun g f x)| ≤
    Real.sqrt (normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x)) *
    (Real.sqrt (g.inner x v v) *
      Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))) at hh
  rw [mvfderiv_normGradSqFun g f x v, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)
  convert hb using 1
  change 2 * _ * Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) * _ = _
  ring

/-- The Bochner cutoff flux is absorbed by one Hessian-energy term and four
gradient-square cutoff terms. This is pointwise and needs no compactness. -/
theorem abs_bochner_cutoff_flux_le
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) (v : TangentSpace I x) (c : ℝ) :
    |2 * c * mvfderiv I (normGradSqFun g f) x v| ≤
      c ^ 2 * normSq0S g x 2
        (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x) +
      4 * normGradSqFun g f x * g.inner x v v := by
  let H2 := normSq0S g x 2
    (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x)
  let F := normGradSqFun g f x
  let G := g.inner x v v
  have hH : 0 ≤ H2 := normSq0S_nonneg g x 2 _
  have hF : 0 ≤ F := normGradSqFun_nonneg g f x
  have hG : 0 ≤ G := metric_inner_self_nonneg g x v
  have hb := mul_le_mul_of_nonneg_left (abs_mvfderiv_normGradSq_le g f x v)
    (show 0 ≤ 2 * |c| by positivity)
  have hy := two_mul_le_add_sq (|c| * Real.sqrt H2) (2 * Real.sqrt F * Real.sqrt G)
  rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hH, Real.sq_sqrt hF,
    Real.sq_sqrt hG] at hy
  change |2 * c * mvfderiv I (normGradSqFun g f) x v| ≤ c ^ 2 * H2 + 4 * F * G
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change 2 * |c| * |mvfderiv I (normGradSqFun g f) x v| ≤ _
  change 2 * |c| * |mvfderiv I (normGradSqFun g f) x v| ≤
    2 * |c| * (2 * Real.sqrt H2 * Real.sqrt F * Real.sqrt G) at hb
  nlinarith [hy]

end RicciFlow.Geometry.Operator
