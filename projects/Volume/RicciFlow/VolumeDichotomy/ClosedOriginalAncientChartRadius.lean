/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientPointConvergence

/-! # Physical curvature radii at the coordinates of one ancient chart -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open Bamler.SmoothFlow
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The original row curvature radius at the prescribed coordinates, including
infinite radii. For an admitted limiting time only finitely many rows need the
fallback value. -/
def originalAncientChartRadius (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (t : ℝ) (x : K.lim.Carrier) : ℝ≥0∞ := by
  classical
  exact limsup (fun i => if ht : t ∈ (K.chart i).times then
    curvatureRadius (toSolutionOn (P.metric (σ i)) (closedPoleSlab (P.depth (σ i)) h hh))
      (((K.chart i).slice ⟨t, ht⟩ (K.toCarrier i x)).val) t else 0) atTop

/-- Removing the physical admission prefix leaves the original radius unchanged. -/
theorem originalAncientChartRadius_eq_on_admitted_tail (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (t : ℝ) (x : K.lim.Carrier)
    (o : ℕ) (ht : ∀ i, t ∈ (K.chart (i + o)).times) :
    P.originalAncientChartRadius σ K t x = limsup (fun i =>
      curvatureRadius (toSolutionOn (P.metric (σ (i + o)))
        (closedPoleSlab (P.depth (σ (i + o))) h hh))
        (((K.chart (i + o)).slice ⟨t, ht i⟩ (K.toCarrier (i + o) x)).val) t) atTop := by
  classical
  unfold originalAncientChartRadius
  conv_lhs => rw [← map_add_atTop_eq_nat o, ← limsup_comp]
  apply congrArg (fun a : ℕ → ℝ≥0∞ => limsup a atTop)
  funext i
  exact dite_eq_left (ht i)

/-- Each chart point has representatives on the prescribed open rows whose
times eventually equal the chart time and whose radius limsup is the chart radius. -/
theorem original_chart_radius_open_representatives
    (full : Q.times = Iic h) (σ : ℕ → ℕ) (_hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (p : K.lim.Carrier) (t : K.lim.times) :
    let x := K.lim.toSpaceTime (p, t)
    ∃ xs : ∀ i, (P.originalOpenPairs (some (σ i))).flow.SpaceTime,
      let X := extend (P := fun o => P.originalOpenPairs (o.map σ)) x xs
      (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) ∅ ∧
      (∀ᶠ i in atTop, ((xs i).time : ℝ) = t) ∧
      limsup (fun i => curvatureRadius (toSolutionOn (P.metric (σ i))
        (closedPoleSlab (P.depth (σ i)) h hh)) (xs i).point.val (xs i).time) atTop =
          P.originalAncientChartRadius σ K t p := by
  classical
  intro x
  let anchor (i : ℕ) : (P.originalOpenPairs (some (σ i))).flow.SpaceTime := by
    let times := (P.originalOpenPairs_nontrivial full (some (σ i))).nonempty
    let s := Classical.choose times
    have hs := Classical.choose_spec times
    exact ⟨⟨s, hs⟩, Classical.choice ((P.originalOpenPairs (some (σ i))).nonempty_slice ⟨s, hs⟩)⟩
  let xs (i : ℕ) : (P.originalOpenPairs (some (σ i))).flow.SpaceTime :=
    if ht : (t : ℝ) ∈ (K.chart i).times then
      (K.chart i).toSpaceTime (K.toCarrier i p, ⟨t, ht⟩) else anchor i
  let X := extend (P := fun o => P.originalOpenPairs (o.map σ)) x xs
  have chart : ConvergesIff (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅ K.lim K.chart K.toCarrier :=
    ConvergesIff.reindex_congr (show (Option.map σ ∘ Option.map id) = Option.map σ from by
      funext o; cases o <;> rfl) HEq.rfl HEq.rfl HEq.rfl (K.converges_iff id strictMono_id)
  have hx : (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅ := by
    apply (chart p t xs).mpr
    refine ⟨fun _ => (p, (t : ℝ)), ?_, tendsto_const_nhds⟩
    filter_upwards [K.eventually_embedding] with i hi
    have ht := hi.1 t.2
    refine ⟨ht, t.2, ?_⟩
    dsimp only [xs]
    rw [dite_eq_left ht]
  refine ⟨xs, hx, ?_, ?_⟩
  · filter_upwards [K.eventually_embedding] with i hi
    simp only [xs, dite_eq_left (hi.1 t.2)]
    rfl
  · unfold originalAncientChartRadius
    apply limsup_congr
    filter_upwards [K.eventually_embedding] with i hi
    have same : xs i = (K.chart i).toSpaceTime (K.toCarrier i p, ⟨t, hi.1 t.2⟩) :=
      dite_eq_left (hi.1 t.2)
    rw [same, dite_eq_left (hi.1 t.2)]
    rfl

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
