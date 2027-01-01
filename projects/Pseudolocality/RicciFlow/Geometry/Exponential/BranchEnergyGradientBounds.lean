/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.Variation.EndpointShape
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Gronwall
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # First derivative bounds on every exponential energy branch -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Operator
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The gradient of inverse-branch energy has exactly the initial squared speed. -/
theorem branchEnergy_gradient_normSq
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (p : M)
    (B : ExponentialInverseBranch g hg p) (u : TangentSpace I p)
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source) :
    let q := expMapIntrinsic g hg p u
    g.inner q (gradientFun g (branchEnergy g B) q) (gradientFun g (branchEnergy g B) q) =
      g.inner p u u := by
  dsimp only
  rw [grad_branchEnergy B hu]
  exact intrinsicGeodesic_speedSq_eq g hg p u 1

/-- The derivative bound holds on every inverse branch, without a minimizing assumption. -/
theorem branchEnergy_abs_mvfderiv_le
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (p : M)
    (B : ExponentialInverseBranch g hg p) (u : TangentSpace I p)
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    (Y : TangentSpace I (expMapIntrinsic g hg p u)) :
    |mvfderiv I (branchEnergy g B) (expMapIntrinsic g hg p u) Y| ≤
      Real.sqrt (g.inner p u u) * Real.sqrt (g.inner (expMapIntrinsic g hg p u) Y Y) := by
  rw [← inner_gradientFun g (branchEnergy g B)]
  have h := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g
    (expMapIntrinsic g hg p u) (gradientFun g (branchEnergy g B) (expMapIntrinsic g hg p u)) Y
  rw [branchEnergy_gradient_normSq g hg p B u hu] at h
  exact h

end RicciFlow.Geometry.Exponential
