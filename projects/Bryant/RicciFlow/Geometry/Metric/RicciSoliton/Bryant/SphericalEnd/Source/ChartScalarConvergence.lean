/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChart
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # Scalar-curvature convergence on each original smooth convergence chart

Bamler II, Theorem 9.21(a) gives compact spatial metric jets on the chart.
Ziyang Qin's continuity of intrinsic scalar curvature in the metric's
second jet identifies the scalar limits at all compact sets.
-/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace Bamler.MetricFlow.SmoothConvergence
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
variable {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- Scalar curvatures converge uniformly on every compact subset of each
admitted slice, evaluated at the original comparison embeddings. -/
theorem ConvergenceChart.tendstoUniformlyOn_metricScalarAt (K : ConvergenceChart P C J)
    {t : ℝ} (ht : t ∈ K.lim.times) {L : Set K.lim.Carrier} (hL : IsCompact L) :
    TendstoUniformlyOn (fun n x => metricScalarAt ((K.chart n).metric t) (K.toCarrier n x))
      (metricScalarAt (K.lim.metric t)) atTop L := by
  classical
  let g := K.lim.metric t
  let gn := fun n => if h : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart n).dim) ∞
      (K.toCarrier n) then localPullMetric ((K.chart n).metric t) (K.toCarrier n) h else g
  have hconv : MetricCPConvergenceOn L 2 gn g g := by
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (K.metric_tendsto L hL t t (by simpa using ht) 2 ε hε)
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨hD,h⟩ := hN n hn
    simpa only [gn,dite_eq_left hD] using h t ⟨le_rfl,le_rfl⟩
  refine (hconv.tendstoUniformlyOn_metricScalarAt hL).congr ?_
  filter_upwards [K.eventually_embedding] with n hn
  intro x _
  simpa only [gn,dite_eq_left hn.2.2] using
    (metricScalarAt_localPull ((K.chart n).metric t) (K.toCarrier n) hn.2.2 x)

end Bamler.MetricFlow.SmoothConvergence
