/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashPhysicalWindow

/-! # Positive original curvature radius at a pole carrying the Euclidean test law

The intermediate entropy and radius witnesses refer to the original supported
compact approximations and their original marked points. -/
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

/-- The Euclidean bounded-test law and full recentered regular mass place the
actual limit point in a convergence chart, with its original limiting radius positive. -/
theorem RadiusAtlas.positive_radius_of_euclidean_tests
    (hD : D.HasFullKernelMeasure) (z : (P).flow.SpaceTime) (hz : (z.time : ℝ) < 0)
    (xs : ∀ i, (B.subsequencePairs D.index (some i)).flow.SpaceTime)
    (hxs : D.correspondence.PointConvergesWithin (fun o => (extend z xs o).time)
      (fun o => (extend z xs o).point) ∅)
    (hlocal : ∀ q : ℝ, 0 ≤ q → q < 2 → ∃ A B : BoundedPotentialTest,
      DetectMeanBound.{u} A B (8 - 4 * (z.time : ℝ)) q ∧
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ hs : (z.time : ℝ)-τ ∈ (P).times, ∀ hτ : 0 < τ,
        let s : (P).times := ⟨(z.time : ℝ)-τ,hs⟩
        let h : s < z.time := sub_lt_self _ hτ
        A.threshold < intrinsicEarlierTest (P).flow 4 z s h A ∧
        B.threshold < intrinsicEarlierTest (P).flow 4 z s h B) :
    0 < D.radius z ∧ ∃ i, z ∈ range (D.chart i).lim.toSpaceTime := by
  obtain ⟨ε,hε,he1,hreg⟩ := D.exists_supported_nash_regularity
  obtain ⟨A,B',ht,hpass⟩ := hlocal (2-ε) (by linarith) (by linarith)
  let x := extend z xs
  have hiff := D.point_iff id
  rw [Option.map_id] at hiff
  have hx : D.terminalCorrespondence.PointConvergesWithin (fun o => (x o).time)
      (fun o => (x o).point) {0} := (hiff _ _).2 hxs
  obtain ⟨r,hr,hN⟩ := D.exists_original_nash_scale_of_two_test_window hD x hx hz ht hpass
  have hcmp := hreg z hz xs hxs r hr (hN.mono fun i hi => by
    change 2-ε-2 < _ at hi
    rw [show 2-ε-2 = -ε by ring] at hi
    exact hi.le)
  exact ⟨(ENNReal.ofReal_pos.mpr (mul_pos hε hr)).trans_le hcmp.1,hcmp.2⟩

end BryantBlueprint.PhysicalSourceSlabs
