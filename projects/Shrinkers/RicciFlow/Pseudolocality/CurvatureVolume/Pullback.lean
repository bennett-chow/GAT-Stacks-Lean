/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.ModelTransport

/-! # Curvature-volume geometry under actual diffeomorphisms across arbitrary models -/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Pseudolocality
variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N]

omit [I.Boundaryless] [J.Boundaryless] [SigmaCompactSpace N] in
/-- Full tensor norm is preserved by the actual metric pullback across models. -/
theorem curvatureNorm_pullbackCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (x : M) :
    curvatureNorm (Diffeomorph.pullbackMetricCross g Φ) x = curvatureNorm g (Φ x) := by
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (Diffeomorph.pullbackMetricCross g Φ) x
  apply congrArg Real.sqrt
  exact normSq0S_pullbackCross_eval_of_orthonormal g Φ x 4 basis hON
    (metricRm04 (Diffeomorph.pullbackMetricCross g Φ) x) (metricRm04 g (Φ x))
    (metricRm04_cross g Φ x)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [J.Boundaryless] in
/-- Exact extended volume of a transported ambient metric ball. -/
theorem volume_ball_pullbackCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (p : M) (r : ℝ) :
    riemannianVolumeMeasure I M (Diffeomorph.pullbackMetricCross g Φ)
        (riemannianBallOf (Diffeomorph.pullbackMetricCross g Φ) p r) =
      riemannianVolumeMeasure J N g (riemannianBallOf g (Φ p) r) := by
  have hm : MeasurableEmbedding (Φ.symm : N → M) :=
    Φ.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [riemannianVolumeMeasure_pullback_cross]
  erw [hm.map_apply]
  congr 1
  ext y
  simp only [mem_preimage, riemannianBallOf, mem_ofPred_eq,
    riemannianEDistOf_pullbackMetricCross, Φ.apply_symm_apply]

omit [J.Boundaryless] in
/-- Initial curvature and volume are preserved with the dimension identified by
an actual tangent equivalence, not an assumed change of dimension. -/
theorem initialCurvatureVolume_pullbackCross_iff
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (p : M) (r δ : ℝ) :
    InitialCurvatureVolume (Diffeomorph.pullbackMetricCross g Φ) p r δ ↔
      InitialCurvatureVolume g (Φ p) r δ := by
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F :=
    (Φ.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0) p).toLinearEquiv.finrank_eq
  have homega := congrArg (fun n : ℕ =>
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) hdim
  unfold InitialCurvatureVolume
  rw [homega, hdim, volume_ball_pullbackCross]
  constructor
  · rintro ⟨hc, hv⟩
    refine ⟨fun y hy => ?_, hv⟩
    have hh := hc (Φ.symm y) (by
      simpa only [riemannianBallOf, mem_ofPred_eq, riemannianEDistOf_pullbackMetricCross,
        Φ.apply_symm_apply] using hy)
    simpa only [curvatureNorm_pullbackCross, Φ.apply_symm_apply] using hh
  · rintro ⟨hc, hv⟩
    refine ⟨fun x hx => ?_, hv⟩
    rw [curvatureNorm_pullbackCross]
    exact hc (Φ x) (by
      simpa only [riemannianBallOf, mem_ofPred_eq, riemannianEDistOf_pullbackMetricCross] using hx)

omit [I.Boundaryless] [J.Boundaryless] [SigmaCompactSpace N] in
/-- The full estimate, with all times and points, is invariant under an actual diffeomorphism. -/
theorem curvatureVolumeEstimate_pullbackCross_iff
    (g : ℝ → SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (p : M) (a T r ε : ℝ) :
    CurvatureVolumeEstimate (fun t => Diffeomorph.pullbackMetricCross (g t) Φ) p a T r ε ↔
      CurvatureVolumeEstimate g (Φ p) a T r ε := by
  constructor
  · intro h t ht y hy
    have hh := h t ht (Φ.symm y) (by
      simpa only [riemannianBallOf, mem_ofPred_eq, riemannianEDistOf_pullbackMetricCross,
        Φ.apply_symm_apply] using hy)
    simpa only [curvatureNorm_pullbackCross, Φ.apply_symm_apply] using hh
  · intro h t ht x hx
    rw [curvatureNorm_pullbackCross]
    exact h t ht (Φ x) (by
      simpa only [riemannianBallOf, mem_ofPred_eq, riemannianEDistOf_pullbackMetricCross] using hx)

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
/-- The actual Ricci equation and local endpoint coefficient extensions pull
back on the same physical slab. -/
theorem isRicciFlowOn_pullbackCross
    {g : ℝ → SmoothRiemannianMetric J N} {a b : ℝ} (hab : a < b)
    (hg : IsRicciFlowOn g (Icc a b)) (Φ : M ≃ₘ⟮I, J⟯ N) :
    IsRicciFlowOn (fun t => Diffeomorph.pullbackMetricCross (g t) Φ) (Icc a b) := by
  refine ⟨RicciFlow.Geometry.Metric.Family.locallySmoothOn_of_pullback_inner g hab
    hg.metric_local_extension _ Φ Φ.contMDiff
    (fun t _ x v w => Diffeomorph.pullbackMetricCross_inner (g t) Φ x v w), ?_⟩
  intro t ht x v w
  have hh := hg.equation t ht (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w)
  simpa only [Diffeomorph.pullbackMetricCross_inner, ricciTensor_pullbackMetricCross] using hh

omit [I.Boundaryless] [J.Boundaryless] [SigmaCompactSpace N] in
/-- The same individual global cap works after pullback. -/
theorem UniformCurvatureBound.pullbackCross
    {g : ℝ → SmoothRiemannianMetric J N} {U : Set ℝ}
    (hg : UniformCurvatureBound g U) (Φ : M ≃ₘ⟮I, J⟯ N) :
    UniformCurvatureBound (fun t => Diffeomorph.pullbackMetricCross (g t) Φ) U := by
  obtain ⟨C, hC, hb⟩ := hg
  refine ⟨C, hC, fun t ht x => ?_⟩
  rw [curvatureNorm_pullbackCross]
  exact hb t ht (Φ x)

end RicciFlow.Pseudolocality
