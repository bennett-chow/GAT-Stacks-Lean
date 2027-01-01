/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalAffineBallNash
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-! # Heat-scale ball masses in original closed and supported physical coordinates -/
noncomputable section
open Set Filter MeasureTheory Real Bamler Manifold DifferentialGeometry TopologicalSpace Metric
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler.MetricFlowPair
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- Transfer the exact ball mass of an arbitrary original pole and mark, in the
same coordinates used for unit-heat-lag Nash comparison. -/
theorem supported_ball_mass_at_heat_scale (j : ℕ) (s t : physicalWindow j) (hst : s < t)
    (x : (B.supportedPair j).flow.Slice t) (z : (B.supportedPair j).flow.Slice s) (r : ℝ) :
    let τ := (t : ℝ)-s
    let g := (B.originalSolution j).base.metric
    let G := scaleMetric τ⁻¹ (inv_pos.mpr (sub_pos.mpr hst)) (g s)
    ((B.supportedPair j).flow.kernel s t hst.le x).real (ball z r) =
      (conjugateKernelMeasure g (B.normalizedKernel j) t x.val s).real
        (riemannianBallOf G z.val (r / sqrt τ)) := by
  intro τ g G
  let V := ball (α := (B.flow j).Slice s) z.val r
  have hV : V = riemannianBallOf (g s) z.val r := by
    ext y
    change dist y z.val < r ↔ riemannianEDistOf (M := S.Space) (g s) z.val y < ENNReal.ofReal r
    rw [dist_comm, ← edist_lt_ofReal]
    rfl
  have hm := ofConjugateHeatFlowSupport_map_kernel (B.measures j) s t hst.le x
  have hmap := Measure.map_apply (μ := (B.supportedPair j).flow.kernel s t hst.le x)
    ((B.measures j).restrictSupport_measurableEmbedding s).measurable
    (show MeasurableSet V from isOpen_ball.measurableSet)
  have he := hmap.symm.trans (congrArg (fun ν => (ν : Measure ((B.flow j).Slice s)) V) hm)
  have he' := congrArg (fun ν : Measure S.Space => ν V) (B.flow_kernel j hst.le x.val)
  have he'' : ((B.supportedPair j).flow.kernel s t hst.le x) (ball z r) =
      (conjugateKernelMeasure g (B.normalizedKernel j) t x.val s) V := he.trans he'
  have hscl : riemannianBallOf G z.val (r / sqrt τ) = riemannianBallOf (g s) z.val r := by
    rw [show r / sqrt τ = sqrt τ⁻¹ * r by rw [Real.sqrt_inv,div_eq_mul_inv,mul_comm]]
    exact edistBall_scale τ⁻¹ _ (g s) z.val r
  rw [hscl,← hV]
  exact congrArg ENNReal.toReal he''
end BryantBlueprint.PhysicalSourceSlabs
