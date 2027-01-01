/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.Statements
import RicciFlow.Geometry.Metric.ModelChange
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
import DifferentialGeometry.Geometry.Curvature.LocalIsometry
import DifferentialGeometry.Geometry.Curvature.RicciPullback

/-!
# Genuine transport of the curvature-volume contract between models

The underlying points and time variable are unchanged. Distance, volume and
full curvature norm are proved to agree for the transported metric. The
within-slab Ricci equation and local coefficient extensions are transported.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Flow
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Pseudolocality
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
/-- The tensor norm is invariant under the actual metric pullback. -/
theorem curvatureNorm_modelChange [SigmaCompactSpace M] (e : E ≃L[ℝ] F)
    (g : SmoothRiemannianMetric I M) (x : M) :
    curvatureNorm (modelChangeMetric e g) x = curvatureNorm g x := by
  let Φ : M ≃ₘ⟮I.transContinuousLinearEquiv e, I⟯ M :=
    (e.toTransContinuousLinearEquiv I M).symm
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (Diffeomorph.pullbackMetricCross g Φ) x
  apply congrArg Real.sqrt
  exact normSq0S_pullbackCross_eval_of_orthonormal g Φ x 4 basis hON
    (metricRm04 (Diffeomorph.pullbackMetricCross g Φ) x) (metricRm04 g (Φ x))
    (metricRm04_cross g Φ x)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The actual metric balls agree as sets, including all radii. -/
theorem riemannianBallOf_modelChange (e : E ≃L[ℝ] F)
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) :
    riemannianBallOf (modelChangeMetric e g) p r = riemannianBallOf g p r := by
  ext x
  simp only [riemannianBallOf, mem_ofPred_eq, modelChangeMetric_edist]

/-- The exact initial curvature and volume contract survives model transport. -/
theorem initialCurvatureVolume_modelChange_iff [SigmaCompactSpace M]
    (e : E ≃L[ℝ] F) (g : SmoothRiemannianMetric I M) (p : M) (r δ : ℝ) :
    InitialCurvatureVolume (modelChangeMetric e g) p r δ ↔
      InitialCurvatureVolume g p r δ := by
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E := e.toLinearEquiv.finrank_eq.symm
  have homega := congrArg (fun n : ℕ =>
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) hdim
  unfold InitialCurvatureVolume
  rw [homega]
  simp only [riemannianBallOf_modelChange,
    curvatureNorm_modelChange, modelChangeMetric_volume, hdim]

omit [I.Boundaryless] in
/-- No spatial or temporal window is changed by the model adapter. -/
theorem curvatureVolumeEstimate_modelChange_iff [SigmaCompactSpace M]
    (e : E ≃L[ℝ] F) (g : ℝ → SmoothRiemannianMetric I M)
    (p : M) (t₀ T r ε : ℝ) :
    CurvatureVolumeEstimate (fun t => modelChangeMetric e (g t)) p t₀ T r ε ↔
      CurvatureVolumeEstimate g p t₀ T r ε := by
  simp only [CurvatureVolumeEstimate, riemannianBallOf_modelChange, curvatureNorm_modelChange]

/-- Transport the actual equation within the original physical slab. -/
theorem isRicciFlowOn_modelChange (e : E ≃L[ℝ] F)
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a < b)
    (hg : IsRicciFlowOn g (Icc a b)) :
    letI := boundaryless_modelChange (I := I) e
    IsRicciFlowOn (fun t => modelChangeMetric e (g t)) (Icc a b) := by
  let := boundaryless_modelChange (I := I) e
  refine ⟨modelChangeMetric_locallySmooth e hab hg.metric_local_extension, ?_⟩
  intro t ht x v w
  let Φ : M ≃ₘ⟮I.transContinuousLinearEquiv e, I⟯ M :=
    (e.toTransContinuousLinearEquiv I M).symm
  have h := hg.equation t ht (Φ x) (mfderiv (I.transContinuousLinearEquiv e) I Φ x v)
    (mfderiv (I.transContinuousLinearEquiv e) I Φ x w)
  simpa only [modelChangeMetric, Diffeomorph.pullbackMetricCross_inner,
    ricciTensor_pullbackMetricCross] using h

end RicciFlow.Pseudolocality
