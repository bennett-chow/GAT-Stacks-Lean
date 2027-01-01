/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.Variation.EndpointShape
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Gronwall
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Two-sided energy Hessian bounds on short exponential branches -/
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

/-- Curvature control along a short geodesic bounds the absolute Hessian of the
actual inverse-branch energy. No minimizing-geodesic or curvature-derivative
assumption is required. -/
theorem branchEnergy_abs_hess_le_of_small_curvature
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (p : M)
    (B : ExponentialInverseBranch g hg p) (u : TangentSpace I p)
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    {K : ℝ} (hK : 0 ≤ K) (hRm : IntrinsicRm04Bound g hg p u K)
    (hsmall : gronwallBound 0
      (max (Real.sqrt (Module.finrank ℝ E : ℝ) * K * g.inner p u u) 1)
      (Real.sqrt (Module.finrank ℝ E : ℝ) * K * g.inner p u u) 1 ≤ 1 / 4)
    (Y : TangentSpace I (intrinsicGeodesic g hg p u 1)) :
    |hessFun g (branchEnergy g B) (intrinsicGeodesic g hg p u 1) Y Y| ≤
      (2 * Real.exp (max (Real.sqrt (Module.finrank ℝ E : ℝ) * K * g.inner p u u) 1)) *
        g.inner (intrinsicGeodesic g hg p u 1) Y Y := by
  let A := Real.sqrt (Module.finrank ℝ E : ℝ) * K * g.inner p u u
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK)
    (metric_inner_self_nonneg g p u)
  obtain ⟨w, hw⟩ := exists_intrinsicJacobi_one_eq g hg p B hu Y
  let γ := intrinsicGeodesic (I := I) g hg p u
  let J := intrinsicJacobi (I := I) g hg p u w
  have hODE := intrinsicJacobi_ode g hg p u w hK hRm
  simp only [Fintype.card_fin] at hODE
  have hlower := (intrinsicJacobi_bounds g hg p u w hA zero_lt_one hODE).2 1
    (by norm_num)
  have hscale : gronwallBound 0 (max A 1) (A * Real.sqrt (g.inner p w w)) 1 =
      Real.sqrt (g.inner p w w) * gronwallBound 0 (max A 1) A 1 := by
    rw [mul_comm A, gronwallBound_zero_mul_eps]
  simp only [one_mul] at hlower
  rw [hscale, hw] at hlower
  have herror := mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg (g.inner p w w))
  have hwbound : Real.sqrt (g.inner p w w) ≤
      2 * Real.sqrt (g.inner (γ 1) Y Y) := by
    change Real.sqrt (g.inner p w w) -
      Real.sqrt (g.inner p w w) * gronwallBound 0 (max A 1) A 1 ≤
        Real.sqrt (g.inner (γ 1) Y Y) at hlower
    nlinarith [Real.sqrt_nonneg (g.inner p w w)]
  have hpair := intrinsicJacobi_pair g hg p u w hA zero_lt_one (by
    intro t ht
    have hs := Real.sqrt_le_sqrt (hODE t ht)
    rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA] at hs
    exact hs)
  have hderiv := hpair.2 1 (by norm_num)
  rw [gronwallBound_ε0, mul_one] at hderiv
  have hderivbound : Real.sqrt (g.inner (γ 1)
      (covDerivAlong g γ J 1) (covDerivAlong g γ J 1)) ≤
      2 * Real.exp (max A 1) * Real.sqrt (g.inner (γ 1) Y Y) := by
    exact hderiv.trans ((mul_le_mul_of_nonneg_right hwbound
      (Real.exp_pos _).le).trans_eq (by ring))
  have hh := branchEnergy_hess B hu (w₁ := w) (w₂ := w)
  dsimp only at hh
  rw [hw] at hh
  rw [hh]
  have hcs := g.abs_metric_inner_le_sqrt_metric_quadratic (γ 1)
    (covDerivAlong g γ J 1) Y
  calc
    _ ≤ Real.sqrt (g.inner (γ 1) (covDerivAlong g γ J 1)
        (covDerivAlong g γ J 1)) * Real.sqrt (g.inner (γ 1) Y Y) := hcs
    _ ≤ (2 * Real.exp (max A 1) * Real.sqrt (g.inner (γ 1) Y Y)) *
        Real.sqrt (g.inner (γ 1) Y Y) :=
      mul_le_mul_of_nonneg_right hderivbound (Real.sqrt_nonneg _)
    _ = (2 * Real.exp (max A 1)) * g.inner (γ 1) Y Y := by
      rw [mul_assoc, Real.mul_self_sqrt (metric_inner_self_nonneg g (γ 1) Y)]

end RicciFlow.Geometry.Exponential
