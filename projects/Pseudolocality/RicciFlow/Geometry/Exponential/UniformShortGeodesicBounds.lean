/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.BranchEnergyHessianBounds
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.LocalJacobi

/-! # One uniform radius for exponential invertibility and energy Hessian bounds -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Operator
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- One radius controls the actual exponential metric, local invertibility and
the two-sided Hessian of every inverse-branch energy at every base point. No
minimizing condition, injectivity radius, or curvature-derivative bound appears. -/
theorem exists_uniform_short_geodesic_bounds
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) {K : ℝ} (hK : 0 ≤ K)
    (hRm : ∀ y : M, Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
      (DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) g y)) ≤ K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ p : M,
      (∀ z ∈ Metric.ball (0 : E) r, ∀ v : E,
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ intrinsicFrameMetric g hg p z v v ∧
          intrinsicFrameMetric g hg p z v v ≤ 2 * ‖v‖ ^ 2) ∧
      IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (intrinsicFramedExp g hg p)
        (Metric.ball (0 : E) r) ∧
      ∀ (u : TangentSpace I p), Real.sqrt (g.inner p u u) ≤ r →
        ∀ (B : ExponentialInverseBranch g hg p),
          tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source →
          ∀ Y : TangentSpace I (intrinsicGeodesic g hg p u 1),
            |hessFun g (branchEnergy g B) (intrinsicGeodesic g hg p u 1) Y Y| ≤
              (2 * Real.exp (max (Real.sqrt (Module.finrank ℝ E : ℝ) * K) 1)) *
                g.inner (intrinsicGeodesic g hg p u 1) Y Y := by
  obtain ⟨r, hr, hr1, herror⟩ :=
    exists_uniform_local_jacobi_scale (Module.finrank ℝ E) (R := 1) (by norm_num) hK
  refine ⟨r, hr, hr1, fun p => ⟨?_, ?_, ?_⟩⟩
  · intro z hz v
    have hzr : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact intrinsicFrameMetric_bounds_of_local_curvature g hg p hK
      (R := 1) (fun y _ => hRm y) (hzr.trans_le hr1)
      (herror ‖z‖ (norm_nonneg _) hzr.le) v
  · exact intrinsicFrame_localOn_of_local_curvature g hg p hK hr1
      (fun y _ => hRm y) herror
  · intro u hu B hB Y
    have hq : 0 ≤ g.inner p u u := metric_inner_self_nonneg g p u
    have hsmall := herror (Real.sqrt (g.inner p u u)) (Real.sqrt_nonneg _) hu
    rw [Real.sq_sqrt hq] at hsmall
    have hh := branchEnergy_abs_hess_le_of_small_curvature g hg p B u hB hK
      (fun t _ => hRm _) hsmall Y
    have hq1 : g.inner p u u ≤ 1 := by
      have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).2
        (hu.trans hr1)
      simpa only [Real.sq_sqrt hq, one_pow] using hs
    have hA : Real.sqrt (Module.finrank ℝ E : ℝ) * K * g.inner p u u ≤
        Real.sqrt (Module.finrank ℝ E : ℝ) * K := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1
        (mul_nonneg (Real.sqrt_nonneg _) hK)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (max_le_max hA le_rfl))
        (by norm_num : (0 : ℝ) ≤ 2)) (metric_inner_self_nonneg g _ Y))

end RicciFlow.Geometry.Exponential
