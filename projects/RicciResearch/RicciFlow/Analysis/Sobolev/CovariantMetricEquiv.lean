/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantMetricComparison

/-!
# Canonical metric change for covariant Sobolev spaces

The bounded equivalence extends identity on actual smooth tensor sections.
It is compatible with composition of metric changes and with lowering the
Sobolev order; no comparison witnesses or spectral choices are required.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private def metricChange (q g : SmoothRiemannianMetric I M) (s n : ℕ) :
    TensorHs q 0 s (n : ℝ) →L[ℝ] TensorHs g 0 s (n : ℝ) :=
  ((ccToHsLin g s (n : ℝ)).comp (tensorCoreMetricEquiv q g 0 s).toLinearMap).extendOfNorm
     (ccToHsLin q s (n : ℝ))

private theorem metricChange_core (q g : SmoothRiemannianMetric I M) (s n : ℕ)
    (T : SmoothCcTensor q 0 s) :
    metricChange q g s n (ccTensorToHs q s (n : ℝ) T) =
      ccTensorToHs g s (n : ℝ) (tensorCoreMetricEquiv q g 0 s T) := by
  obtain ⟨C, _, hc⟩ := exists_norm_ccTensorToHs_metric_le q g s n
  exact LinearMap.extendOfNorm_eq (ccToHsLin_dense q s (by positivity)) ⟨C, hc⟩ T

private theorem metricChange_inverse (q g : SmoothRiemannianMetric I M) (s n : ℕ) :
    Function.LeftInverse (metricChange g q s n) (metricChange q g s n) := by
  intro u
  refine (ccToHsLin_dense q s (by positivity : (0 : ℝ) ≤ (n : ℝ))).induction_on u
    (isClosed_eq ((metricChange g q s n).continuous.comp (metricChange q g s n).continuous)
      continuous_id) ?_
  intro T
  simp only [ccToHsLin_apply, metricChange_core]
  rfl

/-- Canonical identity of covariant tensor Sobolev spaces defined by two
smooth metrics, preserving the integer order and the underlying section. -/
def covariantHsMetricEquiv (q g : SmoothRiemannianMetric I M) (s n : ℕ) :
    TensorHs q 0 s (n : ℝ) ≃L[ℝ] TensorHs g 0 s (n : ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (metricChange q g s n) (metricChange g q s n)
    (metricChange_inverse q g s n) (metricChange_inverse g q s n)

/-- The equivalence changes no smooth tensor field. -/
theorem covariantHsMetricEquiv_ccTensorToHs (q g : SmoothRiemannianMetric I M)
    (s n : ℕ) (T : SmoothCcTensor q 0 s) :
    covariantHsMetricEquiv q g s n (ccTensorToHs q s (n : ℝ) T) =
      ccTensorToHs g s (n : ℝ) (tensorCoreMetricEquiv q g 0 s T) :=
  metricChange_core q g s n T

/-- Reversing the metrics gives the inverse equivalence. -/
theorem covariantHsMetricEquiv_symm (q g : SmoothRiemannianMetric I M) (s n : ℕ) :
    (covariantHsMetricEquiv q g s n).symm = covariantHsMetricEquiv g q s n := rfl

/-- Successive metric changes agree with the direct change. -/
theorem covariantHsMetricEquiv_trans (q g h : SmoothRiemannianMetric I M) (s n : ℕ) :
    (covariantHsMetricEquiv q g s n).trans (covariantHsMetricEquiv g h s n) =
      covariantHsMetricEquiv q h s n := by
  apply ContinuousLinearEquiv.ext
  funext u
  refine (ccToHsLin_dense q s (by positivity : (0 : ℝ) ≤ (n : ℝ))).induction_on u
    (isClosed_eq ((covariantHsMetricEquiv g h s n).continuous.comp
      (covariantHsMetricEquiv q g s n).continuous) (covariantHsMetricEquiv q h s n).continuous) ?_
  intro T
  simp only [ccToHsLin_apply, ContinuousLinearEquiv.trans_apply,
    covariantHsMetricEquiv_ccTensorToHs]
  rfl

/-- Metric change commutes with the canonical inclusion into every lower
integer Sobolev order, on the whole completed space. -/
theorem covariantHsMetricEquiv_inclusion (q g : SmoothRiemannianMetric I M)
    (s : ℕ) {n m : ℕ} (hnm : n ≤ m) (u : TensorHs q 0 s (m : ℝ)) :
    covariantHsMetricEquiv q g s n
        (tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ)) u) =
      tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
        (covariantHsMetricEquiv q g s m u) := by
  let Jq := tensorHsInclusion (g := q) (r := 0) (s := s)
    (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
  let Jg := tensorHsInclusion (g := g) (r := 0) (s := s)
    (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
  refine (ccToHsLin_dense q s (by positivity : (0 : ℝ) ≤ (m : ℝ))).induction_on u
    (isClosed_eq ((covariantHsMetricEquiv q g s n).continuous.comp Jq.continuous)
      (Jg.continuous.comp (covariantHsMetricEquiv q g s m).continuous)) ?_
  intro T
  simp only [ccToHsLin_apply, tensorHsInclusion_ccTensorToHs,
    covariantHsMetricEquiv_ccTensorToHs]

end RicciFlow.Analysis.Sobolev
