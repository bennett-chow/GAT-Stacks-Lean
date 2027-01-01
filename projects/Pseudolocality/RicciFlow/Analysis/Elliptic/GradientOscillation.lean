/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Local scalar oscillation from the actual metric gradient -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
namespace RicciFlow.Analysis.Elliptic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
  instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- An actual metric gradient bound controls the scalar manifold derivative. -/
theorem scalar_mfderiv_bound_of_gradient_bound (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) {B : ℝ}
    (hb : Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) ≤ B)
    (v : TangentSpace I x) :
    ‖(mfderiv I 𝓘(ℝ, ℝ) f x v : ℝ)‖ ≤ B * Real.sqrt (g.inner x v v) := by
  change |mvfderiv (I := I) f x v| ≤ B * Real.sqrt (g.inner x v v)
  rw [← inner_gradientFun g f x v]
  exact (g.abs_metric_inner_le_sqrt_metric_quadratic x (gradientFun g f x) v).trans
    (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))

set_option backward.isDefEq.respectTransparency false in
/-- A local gradient bound controls actual scalar oscillation from the ball
center. No completeness, global regularity or global gradient bound is added. -/
theorem abs_sub_le_of_local_gradient_bound (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (o : M) {R r B : ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g o R)) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ riemannianBallOf g o R,
      Real.sqrt (g.inner z (gradientFun g f z) (gradientFun g f z)) ≤ B)
    (hr : 0 ≤ r) (hrR : r < R) {y : M}
    (hy : y ∈ riemannianClosedBallOf g o r) : |f y - f o| ≤ B * r := by
  have hh := DifferentialGeometry.Geometry.norm_sub_le_mul_of_mfderiv_bound_on_ball
    g o hf hB (fun z hz v => scalar_mfderiv_bound_of_gradient_bound g f z (hbound z hz) v)
    hr hrR hy
  simpa only [Real.norm_eq_abs] using hh

end RicciFlow.Analysis.Elliptic
