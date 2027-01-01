/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CanonicalPhysicalFlows
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointedVariance
import RicciFlow.MeasureTheory.MetricVariance.BallMoment
import RicciFlow.MeasureTheory.MetricVariance.MassBallRadius

/-! # Second moments about a marked majority ball of the actual closed stage -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open Manifold DifferentialGeometry Metric
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- At every original approximating time in the canonical closed window, the true
distinguished probability satisfies the dimensional independent-pair bound. -/
theorem self_variance_le (j : ℕ) (v : (R.approximant (B.index j)).times)
    (hv : (v : ℝ) ∈ physicalWindow j) :
    (B.measures j).variance ⟨v, hv⟩ ≤ ENNReal.ofReal ((bamlerHn 4 : ℝ≥0) * -(v : ℝ)) := by
  let n := B.index j
  let : NeZero (R.scale n) := R.scale_ne n
  let : NeZero (R.secondScale n) := R.secondScale_ne n
  have hcon := S.isHConcentrated.rescaledPointedPair (R.time n) (R.pole n) (R.scale n)
  have h := hcon.rescaledPointed_variance_le ⟨R.secondTime, R.actual n⟩ (R.secondPole n)
    (R.secondScale n) v
  let μ := ((R.approximant n).conjugate.probability v).toMeasure
  have he := metricVariance_map_isometry μ μ (B.sliceIsometry j v hv).isometry
  rw [show μ.map (B.sliceIsometry j v hv) = _ from B.map_sliceIsometry_probability j v hv] at he
  exact he.trans_le h

/-- A quantitative moment about the given physical mark follows even when that
mark is supplied by a chart comparison and need not minimize the second moment. -/
theorem anchored_variance_le (j : ℕ) (v : (R.approximant (B.index j)).times)
    (hv : (v : ℝ) ∈ physicalWindow j) (x : (B.flow j).Slice ⟨v, hv⟩) {r : ℝ} (hr : 0 ≤ r)
    (hm : (1 / 2 : ℝ≥0∞) < ((B.measures j).probability ⟨v, hv⟩).toMeasure
      (riemannianClosedBallOf (M := S.Space) (R.physicalMetricFamily (B.index j) v) x r)) :
    metricVariance (Measure.dirac x) ((B.measures j).probability ⟨v, hv⟩).toMeasure ≤
      2 * ENNReal.ofReal (r+1)^2 + 4 * ENNReal.ofReal ((bamlerHn 4 : ℝ≥0) * -(v : ℝ)) := by
  let μ := ((B.measures j).probability ⟨v, hv⟩).toMeasure
  have hball : 1/2 ≤ μ (ball x (r + 1)) := hm.le.trans (measure_mono (by
    intro y hy
    change riemannianEDistOf (M := S.Space) (R.physicalMetricFamily (B.index j) v) x y ≤ _ at hy
    rw [mem_ball,dist_comm,← edist_lt_ofReal]
    change riemannianEDistOf (M := S.Space) (R.physicalMetricFamily (B.index j) v) x y < _
    exact hy.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr |>.mpr (lt_add_one r))))
  exact (metricVariance_dirac_le_of_half_le_measure_ball μ x (r+1) hball).trans
    (add_le_add_right (mul_le_mul_right (B.self_variance_le j v hv) 4) _)

end BryantBlueprint.PhysicalSourceSlabs
