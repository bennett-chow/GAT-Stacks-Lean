/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.SmoothMetricConformalTopology
import RicciFlow.Geometry.Manifold.PositiveTensorWeights

/-!
# Positive smooth weights realized by the actual conformal metric

Half the smooth logarithm of a positive weight realizes exactly that weight
under the pinned exp(2u) convention. Both the weight and metric may vary.
-/

noncomputable section
open Filter Topology
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.SmoothRiemannianMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Half the actual logarithm realizes precisely the supplied positive factor. -/
theorem conformalFactor_half_log (w : PositiveSmoothFunctions E M) :
    conformalFactor ((1 / 2 : ℝ) • PositiveSmoothFunctions.log w) = w.val := by
  ext x
  change Real.exp (2 * ((1 / 2 : ℝ) * Real.log (w.val x))) = w.val x
  convert Real.exp_log (w.property x) using 1
  congr 1
  ring

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The actual metric tensor of the half-logarithmic conformal metric is weighted by w. -/
theorem metricTensorField_conformalMetric_half_log
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (w : PositiveSmoothFunctions E M) :
    metricTensorField (conformalMetric g ((1 / 2 : ℝ) • PositiveSmoothFunctions.log w)) =
      SmoothTensorTopology.weight w.val (metricTensorField g) := by
  rw [metricTensorField_conformalMetric, conformalFactor_half_log]

omit [FiniteDimensional ℝ E] in
/-- The half-logarithmic metric has exactly the pointwise weighted inner product. -/
theorem conformalMetric_half_log_inner
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (w : PositiveSmoothFunctions E M)
    (x : M) (v z : TangentSpace 𝓘(ℝ, E) x) :
    (conformalMetric g ((1 / 2 : ℝ) • PositiveSmoothFunctions.log w)).inner x v z =
      w.val x * g.inner x v z := by
  rw [conformalMetric_inner]
  change conformalFactor ((1 / 2 : ℝ) • PositiveSmoothFunctions.log w) x * _ = _
  rw [conformalFactor_half_log]

/-- Positive weights and metrics may vary jointly in the actual metric realization. -/
theorem continuous_conformalMetric_half_log :
    Continuous (fun q : PositiveSmoothFunctions E M × SmoothRiemannianMetric 𝓘(ℝ, E) M =>
      conformalMetric q.2 ((1 / 2 : ℝ) • PositiveSmoothFunctions.log q.1)) := by
  apply continuous_conformalMetric_of_continuous _ continuous_snd
  exact (continuous_const (y := (1 / 2 : ℝ))).smul
    (PositiveSmoothFunctions.continuous_log.comp continuous_fst)

/-- Independent continuous positive weights and metrics give a continuous metric family. -/
theorem continuous_conformalMetric_half_log_of_continuous {P : Type*} [TopologicalSpace P]
    {w : P → PositiveSmoothFunctions E M} {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hw : Continuous w) (hg : Continuous g) :
    Continuous (fun p => conformalMetric (g p)
      ((1 / 2 : ℝ) • PositiveSmoothFunctions.log (w p))) := by
  apply continuous_conformalMetric_of_continuous _ hg
  exact (continuous_const (y := (1 / 2 : ℝ))).smul
    (PositiveSmoothFunctions.continuous_log.comp hw)

/-- Simultaneously converging positive weights and metrics converge after realization. -/
theorem tendsto_conformalMetric_half_log {P : Type*} {l : Filter P}
    {w : P → PositiveSmoothFunctions E M} {v : PositiveSmoothFunctions E M}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {h : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hw : Tendsto w l (𝓝 v)) (hg : Tendsto g l (𝓝 h)) :
    Tendsto (fun p => conformalMetric (g p) ((1 / 2 : ℝ) • PositiveSmoothFunctions.log (w p)))
      l (𝓝 (conformalMetric h ((1 / 2 : ℝ) • PositiveSmoothFunctions.log v))) := by
  apply tendsto_conformalMetric _ hg
  exact (tendsto_const_nhds (x := (1 / 2 : ℝ))).smul
    ((PositiveSmoothFunctions.continuous_log.tendsto v).comp hw)

/-- The actual inverse conformal homeomorphism is realized by the reciprocal weight. -/
theorem conformalHomeomorph_half_log_symm_apply
    (w : PositiveSmoothFunctions E M) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    (conformalHomeomorph ((1 / 2 : ℝ) • PositiveSmoothFunctions.log w)).symm g =
      conformalMetric g ((1 / 2 : ℝ) • PositiveSmoothFunctions.log
        (PositiveSmoothFunctions.inv w)) := by
  rw [conformalHomeomorph_symm_apply]
  congr 1
  ext x
  change -((1 / 2 : ℝ) * Real.log (w.val x)) = (1 / 2 : ℝ) * Real.log (w.val x)⁻¹
  rw [Real.log_inv]
  ring

/-- The explicit-smoothness producer realizes the same continuous family of weighted metrics. -/
theorem continuous_conformalMetricOfContDiff_half_log :
    Continuous (fun q : PositiveSmoothFunctions E M × SmoothRiemannianMetric 𝓘(ℝ, E) M =>
      Geometry.Metric.conformalMetricOfContDiff q.2
        (((1 / 2 : ℝ) • PositiveSmoothFunctions.log q.1) : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
        ((1 / 2 : ℝ) • PositiveSmoothFunctions.log q.1).contMDiff) := by
  simpa only [← conformalMetric_eq_conformalMetricOfContDiff] using
    (continuous_conformalMetric_half_log (E := E) (M := M))

end DifferentialGeometry.SmoothRiemannianMetric
