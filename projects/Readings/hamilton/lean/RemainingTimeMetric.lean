/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The metric in units of the time remaining

When the remaining time falls by a factor of e, the new time advances by one.
We differentiate this actual family of smooth metrics on the fixed manifold.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.SolutionOn
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

/-- The amount of original time left when the logarithmic clock reads σ. -/
def remainingDuration (b σ : ℝ) : ℝ := b * Real.exp (-σ)

theorem remainingDuration_pos {b : ℝ} (hb : 0 < b) (σ : ℝ) : 0 < remainingDuration b σ :=
  mul_pos hb (Real.exp_pos _)

private theorem duration_derivative (b σ : ℝ) :
    HasDerivAt (remainingDuration b) (-remainingDuration b σ) σ := by
  change HasDerivAt (fun y : ℝ => b * Real.exp (-y)) _ σ
  convert ((hasDerivAt_id σ).neg.exp.const_mul b) using 1 <;> simp [remainingDuration]

/-- The observation time in the original flow. -/
def logObservationTime (T b σ : ℝ) : ℝ := T - remainingDuration b σ

theorem logObservationTime_hasDerivAt (T b σ : ℝ) :
    HasDerivAt (logObservationTime T b) (remainingDuration b σ) σ := by
  change HasDerivAt (fun y : ℝ => T - remainingDuration b y) _ σ
  simpa only [neg_neg] using (duration_derivative b σ).const_sub T

/-- The original fixed-manifold metric divided by the remaining time. -/
def remainingTimeMetric (S : SolutionOn (I := I) (M := M) D) (T b : ℝ)
    (hb : 0 < b) (σ : ℝ) : SmoothRiemannianMetric I M :=
  scaleMetric (remainingDuration b σ)⁻¹ (inv_pos.mpr (remainingDuration_pos hb σ))
    (S.base.metric (logObservationTime T b σ))

/-- The covariant two-tensor giving the metric speed in the logarithmic clock. -/
def remainingTimeMetricSpeed (g : SmoothRiemannianMetric I M) :
    Tensor0SBundle.Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
  Tensor0SBundle.metricTensorField g - (2 : ℝ) • metricRicci g

/-- The logarithmic speed tensor evaluated on a fixed pair of tangent vectors. -/
theorem remainingTimeMetricSpeed_apply (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    remainingTimeMetricSpeed g x (vec2 v w) =
      g.inner x v w - 2 * metricRicciAt g x (vec2 v w) := by
  change (Tensor0SBundle.metricTensorField g x) (vec2 v w) -
    2 * metricRicciAt g x (vec2 v w) = _
  rw [Tensor0SBundle.metricTensorField_apply]
  simp [vec2]

/-- The squared norm of the logarithmic speed splits into its scalar and
trace-free parts in dimension three. -/
theorem remainingTimeMetricSpeed_norm_sq (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    Tensor0SBundle.normSq0S g x 2 (remainingTimeMetricSpeed g x) =
      4 * (Tensor0SBundle.normSq0S g x 2 (metricRicciAt g x) - (metricScalarAt g x) ^ 2 / 3) +
        4 / 3 * (metricScalarAt g x - 3 / 2) ^ 2 := by
  have hdim' : Module.finrank ℝ E = 3 := hdim
  have hval : remainingTimeMetricSpeed g x = (-2 : ℝ) •
      (metricRicciAt g x - (1 / 2 : ℝ) • Geometry.Operator.metricTensor0S g x) := by
    change Tensor0SBundle.metricTensorField g x - (2 : ℝ) • metricRicciAt g x = _
    change Geometry.Operator.metricTensor0S g x - (2 : ℝ) • metricRicciAt g x = _
    module
  rw [hval, Tensor0SBundle.normSq0S_smul,
    Tensor0SBundle.normSq0S_sub_smul_metricTensor0S, hdim', ← metricScalarAt_def]
  push_cast
  ring
-- End of remainingTimeMetricSpeed_norm_sq

/-- The same identity written entirely with data at the original scale. -/
theorem remainingTimeMetricSpeed_norm_sq_original (g : SmoothRiemannianMetric I M)
    (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3) {u : ℝ} (hu : 0 < u) :
    let G := scaleMetric u⁻¹ (inv_pos.mpr hu) g
    Tensor0SBundle.normSq0S G x 2 (remainingTimeMetricSpeed G x) =
      4 * u ^ 2 * (Tensor0SBundle.normSq0S g x 2 (metricRicciAt g x) -
        (metricScalarAt g x) ^ 2 / 3) + 4 / 3 * (u * metricScalarAt g x - 3 / 2) ^ 2 := by
  dsimp only
  rw [remainingTimeMetricSpeed_norm_sq _ x hdim, metricScalarAt_scaleMetric,
    metricRicciAt_scaleMetric, Tensor0SBundle.normSq0S_scale, inv_inv]
  ring
-- End of remainingTimeMetricSpeed_norm_sq_original

/-- The logarithmic metric speed on any fixed tangent vectors equals the metric
itself minus twice the covariant Ricci tensor of the original flow. -/
theorem remainingTimeMetric_hasDerivAt (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {T b σ : ℝ} (hb : 0 < b)
    (ht : logObservationTime T b σ ∈ D.regular) (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun s => (S.remainingTimeMetric T b hb s).inner x v w)
      ((S.remainingTimeMetric T b hb σ).inner x v w -
        2 * S.ricciAt (logObservationTime T b σ) x (vec2 v w)) σ := by
  let q := logObservationTime T b σ
  let u := remainingDuration b σ
  have hu : u ≠ 0 := (remainingDuration_pos hb σ).ne'
  have hflow : HasDerivAt (fun r => (S.base.metric r).inner x v w)
      (-2 * S.ricciAt q x (vec2 v w)) q :=
    (hS.equation ⟨q, ht⟩ x v w).hasDerivAt (D.regular_mem_nhds ht)
  have hscale := (duration_derivative b σ).inv hu
  have heval := hflow.comp σ (logObservationTime_hasDerivAt T b σ)
  convert hscale.mul heval using 1
  · funext s
    rfl
  change u⁻¹ * (S.base.metric q).inner x v w - 2 * S.ricciAt q x (vec2 v w) = _
  change _ = -(-u) / u ^ 2 * (S.base.metric q).inner x v w +
    u⁻¹ * (-2 * S.ricciAt q x (vec2 v w) * u)
  field_simp [hu]
  ring
-- End of remainingTimeMetric_hasDerivAt

end DifferentialGeometry.PDE.RicciFlow.SolutionOn
