/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.NormalBall.MetricBounds
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

/-! # Smooth model metric coefficients and small derivatives near constant limits -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual coefficients of a smooth model metric are smooth in the fixed
Euclidean model norm. -/
theorem contDiff_model_metric_inner (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) :
    ContDiff ℝ (F := E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun x => g.inner x) := by
  have h := (NormalBallChart.identity (E := E) (by norm_num : (0 : ℝ) < 1)).metric_cont_diff_on
    g (U := univ) isOpen_univ contMDiffOn_id
  rw [contDiffOn_univ] at h
  rw [NormalBallChart.metric_identity] at h
  exact h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Smooth convergence to constant coefficients makes the actual first metric
derivative uniformly small on every strictly interior closed ball. -/
theorem eventually_small_model_metric_first_derivative
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) {r R ε : ℝ} (hrR : r < R) (hε : 0 < ε)
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) R)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (fun i x => (g i).inner x) (fun _ => B)) :
    ∀ᶠ i in atTop, ∀ z ∈ Metric.closedBall (0 : E) r,
      ‖iteratedFDeriv ℝ (F := E →L[ℝ] E →L[ℝ] ℝ) 1
        (fun x => (g i).inner x) z‖ ≤ ε := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  have h := hconv.tendstoUniformlyOn_iteratedFDeriv Metric.isOpen_ball
    (isCompact_closedBall (0 : E) r) (Metric.closedBall_subset_ball hrR)
    (fun i => (contDiff_model_metric_inner (g i)).contDiffOn) contDiffOn_const 1
  have ht := (Metric.tendstoUniformlyOn_iff.mp h) ε hε
  filter_upwards [ht] with i hi z hz
  have hh := hi z hz
  simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, dist_zero_left] using hh.le

end RicciFlow.Geometry.Exponential
