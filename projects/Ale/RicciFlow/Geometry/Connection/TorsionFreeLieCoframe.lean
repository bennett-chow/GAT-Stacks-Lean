/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ParallelCoframeClosed
import RicciFlow.Geometry.Connection.FrameCoordinatesIsometry
import RicciFlow.Geometry.Connection.QuantitativeLieCoframe

/-! # The exact equivariant Lie coframe of a torsion-free parallelism

The original metric coframe, with zero coefficient bracket, already satisfies
the quantitative weak-coframe contract. No analytic iteration or scalar
inequality is needed, and every original constant frame symmetry is retained.
-/

noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.SmoothOrthonormalParallelism
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual metric coframe of a torsion-free orthonormal parallelism has
zero bracket, exact metric comparison, and the same orthogonal symmetry action.
The bounds permit the same contract used by the positive-dimensional iteration. -/
theorem hasQuantitativeEquivariantLieCoframe_of_torsion_eq_zero
    (P : SmoothOrthonormalParallelism I M ι) (hT : P.connection.torsion = 0)
    (p₀ : M) {ε Q : ℝ} (hε : 0 ≤ ε) (hQ : 1 ≤ Q) :
    P.HasQuantitativeEquivariantLieCoframe μ ε Q := by
  let omega := metricFrameCoordinates P.metric P.frame P.isFrame P.orthonormal
  refine ⟨0, ?_, ?_, ?_, omega, ?_, ?_, ?_⟩
  · simp
  · simp
  · exact (ContinuousLinearMap.opNorm_zero (E := EuclideanSpace ℝ ι)
      (F := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)).le.trans hε
  · intro p
    refine ⟨(contDiffOn_metricFrameCoordinates_in_chart
      P.metric P.frame P.isFrame P.orthonormal p).continuousOn, ?_⟩
    intro u v f hf hc hs
    simpa only [zero_apply, smul_zero, integral_zero] using
      metricFrameCoordinates_weak_closed_of_torsion_eq_zero
        P.metric P.connection P.frame P.isFrame P.orthonormal P.parallel hT p u v f hf hc hs
        (μ := μ)
  · intro x v
    have he : ‖omega x v‖ ^ 2 = P.metric.inner x v v := by
      rw [norm_metricFrameCoordinates, Real.sq_sqrt (metric_inner_self_nonneg P.metric x v)]
    rw [he]
    exact ⟨le_mul_of_one_le_left (metric_inner_self_nonneg P.metric x v) hQ,
      le_mul_of_one_le_left (metric_inner_self_nonneg P.metric x v) hQ⟩
  · intro Φ A hg hX
    obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_of_frame_action
      P.metric P.frame P.isFrame P.orthonormal (Φ.mfderivToContinuousLinearEquiv (by simp) p₀)
      (fun v => hg p₀ v v) A (fun i => hX i p₀)
    refine ⟨L, hL, ?_, ?_⟩
    · simp
    · intro x
      rw [hL]
      exact metricFrameCoordinates_comp_of_frame_action
        P.metric P.frame P.isFrame P.orthonormal (mfderiv I I Φ x) A (fun i => hX i x)

end DifferentialGeometry.SmoothOrthonormalParallelism
