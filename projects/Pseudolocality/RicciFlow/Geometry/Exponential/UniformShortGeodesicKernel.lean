/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.UniformShortGeodesicBounds
import RicciFlow.Geometry.Exponential.ShortGeodesicKernelJoint

/-! # A jointly smooth kernel on one uniform geometric radius -/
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

/-- One radius gives a jointly smooth actual averaging kernel together with the
exponential metric, local inverse and two-sided branch-energy Hessian bounds.
This retains the same radius for mass and derivative integration. -/
theorem exists_uniform_smooth_short_geodesic_kernel
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) {K : ℝ} (hK : 0 ≤ K)
    (hRm : ∀ y : M, Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
      (DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) g y)) ≤ K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ContMDiff (I.prod I) 𝓘(ℝ) ∞
        (fun z : M × M => shortGeodesicKernel g hg r z.1 z.2) ∧ ∀ p : M,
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
  obtain ⟨r, hr, hr1, hb⟩ := exists_uniform_short_geodesic_bounds g hg hK hRm
  refine ⟨r, hr, hr1, ?_, hb⟩
  apply contMDiff_shortGeodesicKernel g hg hr
  intro p v hv
  let z : E := (normalFrame g p).symm v
  have hzv : normalFrame g p z = v := (normalFrame g p).apply_symm_apply v
  have hz : z ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right, ← normalFrame_sqrt g p z, hzv]
    exact hv
  have hnot := intrinsicFrame_not_conj g hg p z (by norm_num : (0 : ℝ) < 1 / 2)
    (fun w => ((hb p).1 z hz w).1)
  obtain ⟨B, hB⟩ := branch_of_not_conj g hg hnot
  refine ⟨B, ?_⟩
  change tangentSpaceModelContinuousLinearEquiv (I := I) p
    (normalFrame g p z) ∈ B.hom.source at hB
  rw [hzv] at hB
  exact hB

end RicciFlow.Geometry.Exponential
