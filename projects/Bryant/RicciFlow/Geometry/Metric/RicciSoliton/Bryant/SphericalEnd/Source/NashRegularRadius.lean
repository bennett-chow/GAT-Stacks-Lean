/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomain
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashRegularPole
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashPositiveRadius

/-! # Positive original curvature radius at every four-dimensional regular pole

This proves the regular-to-smooth direction in Bamler III, Theorem 15.46, for
the supported physical tangent atlases with full recentered kernel measure.
-/
noncomputable section
open Set Filter MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlow.Correspondence
open Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "P" => ofConjugateHeatFlowSupport μ
local notation "Ps" => B.subsequencePairs D.index

/-- An intrinsically four-dimensional regular point in the negative-time limit
belongs to the smooth convergence domain of the original closed flows, and the
actual limiting original curvature radius there is strictly positive. -/
theorem RadiusAtlas.positive_radius_at_regular_four
    (hD : D.HasFullKernelMeasure) (z : (P).flow.SpaceTime) (hz : (z.time : ℝ) < 0)
    (hreg : (P).flow.HasLocalDimension z 4) :
    0 < D.radius z ∧ ∃ i, z ∈ range (D.chart i).lim.toSpaceTime := by
  classical
  let t (i : ℕ) : (Ps (some i)).times := ⟨0, by
    change -((D.index i : ℝ)+1) < 0 ∧ (0 : ℝ) ≤ 0
    exact ⟨neg_neg_of_pos (by positivity),le_rfl⟩⟩
  let ds : ∀ i, (Ps (some i)).flow.SpaceTime :=
    fun i => ⟨t i,Classical.choice ((Ps (some i)).nonempty_slice (t i))⟩
  obtain ⟨xs,hxs⟩ := D.setting.exists_pointConvergesWithin_extend z ds
  have hb := D.point_iff id
  rw [Option.map_id] at hb
  apply D.positive_radius_of_euclidean_tests hD z hz xs ((hb _ _).mp hxs)
  intro q hq₀ hq
  apply exists_regular_pole_two_test_window (D.setting.hConcentrated none) ordConnected_Iic
    (fun t ht => ⟨t-1,(sub_le_self t zero_le_one).trans ht,sub_lt_self _ zero_lt_one⟩)
    z hreg _ hq₀
  norm_num
  exact hq

end BryantBlueprint.PhysicalSourceSlabs
