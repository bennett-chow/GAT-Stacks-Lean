/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorShrinker
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorFlatSlab

/-! # The spatial gradient of the distinguished logarithmic density on flat charts -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- On a Euclidean-embedded interior slice the limiting Nash entropy is the constant in
the exact gradient identity for the actual normalized logarithm of the heat density. -/
theorem ZoomAtlas.flat_potential_gradient (A : E.ZoomAtlas p) (i : A.chartIndex)
    {s : ℝ} (hs : s ∈ interior (A.chart i).lim.times) (hneg : s < 0)
    (j : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, hneg.le⟩ → Euc 4) (hj : Isometry j)
    (y : (A.chart i).lim.Carrier) :
    (-s) * normGradSqFun ((A.chart i).lim.metric s) (A.potential i s) y =
      A.potential i s y - E.entropy := by
  let v : (A.chart i).lim.times := ⟨s,interior_subset hs⟩
  have hd := A.chart_dim i v hneg y
  let : NeZero (Module.finrank ℝ (Euc (A.chart i).lim.dim)) := ⟨by simp [hd,Euc]⟩
  let : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
  obtain ⟨h,he⟩ := A.chart_pullEuclidean i v hneg y j hj
  have hR : metricScalarAt ((A.chart i).lim.metric s) y = 0 := by
    rw [← he, metricScalarAt_localPull,euclideanMetric_scalarCurvature]
  have hH := A.hamilton i hs hneg y
  rw [hR,zero_add] at hH
  linarith

/-- The gradient grows at most as the square root of the upper height on every sublevel of
each smooth chart. The estimate has no dependence on the chart or on its component. -/
theorem ZoomAtlas.flat_potential_gradient_sublevel (A : E.ZoomAtlas p) (i : A.chartIndex)
    {s b : ℝ} (hs : s ∈ interior (A.chart i).lim.times) (hneg : s < 0)
    (j : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, hneg.le⟩ → Euc 4) (hj : Isometry j)
    (y : (A.chart i).lim.Carrier) (hy : A.potential i s y ≤ b) :
    Real.sqrt (normGradSqFun ((A.chart i).lim.metric s) (A.potential i s) y) ≤
      Real.sqrt ((b - E.entropy)/(-s)) := by
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ (neg_pos.mpr hneg),mul_comm, A.flat_potential_gradient i hs hneg j hj]
  linarith

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
