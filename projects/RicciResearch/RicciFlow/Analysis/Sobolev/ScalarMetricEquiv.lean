/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarMetricComparison

/-! Canonical metric change on every nonnegative integer scalar Sobolev
space, extending identity on actual smooth scalar functions. -/

noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff
namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private def metricChange (q g : SmoothRiemannianMetric I M) (k : ℕ) :
    TensorHs q 0 0 (k : ℝ) →L[ℝ] TensorHs g 0 0 (k : ℝ) :=
  (smoothScalarToHs g (k : ℝ)).extendOfNorm (smoothScalarToHs q (k : ℝ))

private theorem metricChange_smooth (q g : SmoothRiemannianMetric I M) (k : ℕ)
    (u : C^∞⟮I, M; ℝ⟯) :
    metricChange q g k (smoothScalarToHs q (k : ℝ) u) = smoothScalarToHs g (k : ℝ) u := by
  obtain ⟨C, _, hc⟩ := exists_norm_smoothScalarToHs_metric_le q g k
  exact LinearMap.extendOfNorm_eq (smoothScalarToHs_denseRange q (by positivity)) ⟨C, hc⟩ u

private theorem metricChange_inverse (q g : SmoothRiemannianMetric I M) (k : ℕ) :
    Function.LeftInverse (metricChange g q k) (metricChange q g k) := by
  intro u
  refine (smoothScalarToHs_denseRange q (by positivity : (0 : ℝ) ≤ (k : ℝ))).induction_on
    u (isClosed_eq ((metricChange g q k).continuous.comp (metricChange q g k).continuous)
      continuous_id) ?_
  intro v
  rw [metricChange_smooth, metricChange_smooth]

/-- Changing the smooth reference metric gives a bounded linear equivalence
at the same integer Sobolev order, constructed from the identity on functions. -/
def scalarHsMetricEquiv (q g : SmoothRiemannianMetric I M) (k : ℕ) :
    TensorHs q 0 0 (k : ℝ) ≃L[ℝ] TensorHs g 0 0 (k : ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (metricChange q g k) (metricChange g q k)
    (metricChange_inverse q g k) (metricChange_inverse g q k)

/-- The equivalence preserves the actual smooth scalar function. -/
theorem scalarHsMetricEquiv_smoothScalarToHs (q g : SmoothRiemannianMetric I M) (k : ℕ)
    (u : C^∞⟮I, M; ℝ⟯) :
    scalarHsMetricEquiv q g k (smoothScalarToHs q (k : ℝ) u) =
      smoothScalarToHs g (k : ℝ) u := metricChange_smooth q g k u

/-- Reversing the metrics is exactly the inverse bounded equivalence. -/
theorem scalarHsMetricEquiv_symm (q g : SmoothRiemannianMetric I M) (k : ℕ) :
    (scalarHsMetricEquiv q g k).symm = scalarHsMetricEquiv g q k := rfl

/-- Metric changes compose canonically, with no choice of spectral basis or
identification left to the caller. -/
theorem scalarHsMetricEquiv_trans (q g h : SmoothRiemannianMetric I M) (k : ℕ) :
    (scalarHsMetricEquiv q g k).trans (scalarHsMetricEquiv g h k) =
      scalarHsMetricEquiv q h k := by
  apply ContinuousLinearEquiv.ext
  funext u
  refine (smoothScalarToHs_denseRange q (by positivity : (0 : ℝ) ≤ (k : ℝ))).induction_on
    u (isClosed_eq ((scalarHsMetricEquiv g h k).continuous.comp
      (scalarHsMetricEquiv q g k).continuous) (scalarHsMetricEquiv q h k).continuous) ?_
  intro v
  simp only [ContinuousLinearEquiv.trans_apply, scalarHsMetricEquiv_smoothScalarToHs]

end RicciFlow.Analysis
