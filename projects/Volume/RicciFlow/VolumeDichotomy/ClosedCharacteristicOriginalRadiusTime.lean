/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicRadiusPhase
import RicciFlow.VolumeDichotomy.ClosedOriginalFixedBandMaps
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartRadius
import RicciFlow.Bamler.Regularity.CurvatureRadiusTime
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Actual original-radius time control before joint cutoff smoothing

The comparison maps are the literal fixed physical maps on the same original
closed rows. Passing the squared inequalities to limsup requires no new
radius selection, no finite-radius hypothesis and no convergence assumption.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Squared extended-radius comparisons survive limsup even at infinity.
Only the eventual original-row comparison is used. -/
theorem radius_limsup_sq_le_of_eventually (f g : ℕ → ℝ≥0∞) (c : ℝ≥0∞)
    (rows : ∀ᶠ i in atTop, f i ^ 2 ≤ g i ^ 2 + c) :
    (limsup f atTop) ^ 2 ≤ (limsup g atTop) ^ 2 + c := by
  have powers (u : ℕ → ℝ≥0∞) :
      (limsup u atTop) ^ 2 = limsup (fun i => u i ^ 2) atTop :=
    by
      have mono : Monotone (fun z : ℝ≥0∞ => z ^ 2) := fun _ _ h => pow_le_pow_left' h 2
      exact mono.map_limsup_of_continuousAt u (ENNReal.continuous_pow 2).continuousAt
  calc
    _ = limsup (fun i => f i ^ 2) atTop := powers f
    _ ≤ limsup (fun i => g i ^ 2 + c) atTop :=
      limsup_le_limsup rows (by isBoundedDefault) (by isBoundedDefault)
    _ = limsup (fun i => g i ^ 2) atTop + c :=
      limsup_add_const atTop (fun i => g i ^ 2) c (by isBoundedDefault) (by isBoundedDefault)
    _ = _ := by rw [← powers g]

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The original limsup radius itself has the dimensional squared-time
law along every prescribed ancient-chart worldline on a compact band. -/
theorem original_ancient_chart_radius_sq_time
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {a b : ℝ} (hab : a ≤ b) (band : Icc a b ⊆ interior K.lim.times)
    (x : K.lim.Carrier) (s t : Icc a b) :
    P.originalAncientChartRadius σ K t x ^ 2 ≤ P.originalAncientChartRadius σ K s x ^ 2 +
        ENNReal.ofReal (2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |(s : ℝ) - t|) ∧
      P.originalAncientChartRadius σ K s x ^ 2 ≤ P.originalAncientChartRadius σ K t x ^ 2 +
        ENNReal.ofReal (2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |(s : ℝ) - t|) := by
  classical
  have fixed := P.original_strict_past_fixed_physical_maps_on_band full hH σ K hab band
  have one (s t : Icc a b) :
      P.originalAncientChartRadius σ K t x ^ 2 ≤ P.originalAncientChartRadius σ K s x ^ 2 +
        ENNReal.ofReal (2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |(s : ℝ) - t|) := by
    unfold originalAncientChartRadius
    apply radius_limsup_sq_le_of_eventually
    filter_upwards [fixed] with i hi
    obtain ⟨admit, he, maps⟩ := hi
    let S := toSolutionOn (P.metric (σ i)) (closedPoleSlab (P.depth (σ i)) h hh)
    have ends : -((P.depth (σ i) : ℝ) + 1) < h := by
      linarith [Nat.cast_nonneg (α := ℝ) (P.depth (σ i))]
    have sol : IsSolutionOn S := (P.ricciFlow (σ i)).isSolutionOn_closed ends Subset.rfl
    have reg : interior (closedPoleSlab (P.depth (σ i)) h hh).carrier ⊆
        (closedPoleSlab (P.depth (σ i)) h hh).regular := by
      change interior (Icc (-((P.depth (σ i) : ℝ) + 1)) h) ⊆
        Ioo (-((P.depth (σ i) : ℝ) + 1)) h
      rw [interior_Icc]
    have st := (K.chart i).times_subset (admit s.2)
    have tt := (K.chart i).times_subset (admit t.2)
    have bound := curvatureRadius_sq_le_sq_add_time S sol ordConnected_Icc reg st.2 tt.2
      (((K.chart i).slice ⟨a, admit (left_mem_Icc.mpr hab)⟩ (K.toCarrier i x)).val)
    rw [dite_eq_left (admit t.2), dite_eq_left (admit s.2), (maps.1 t x), (maps.1 s x)]
    exact bound
  refine ⟨one s t, ?_⟩
  simpa only [abs_sub_comm] using one t s

/-- The same literal original radius gives the required r⁻² modulus of the
raw joint cutoff phase on every admitted physical time band. -/
theorem original_ancient_chart_radius_phase_time_modulus
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {a b : ℝ} (hab : a ≤ b) (band : Icc a b ⊆ interior K.lim.times)
    (x : K.lim.Carrier) {r : ℝ} (hr : 0 < r) (s t : Icc a b) :
    |characteristicRadiusPhase r (P.originalAncientChartRadius σ K t x) -
      characteristicRadiusPhase r (P.originalAncientChartRadius σ K s x)| ≤
      (2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1)) / (3 * r ^ 2) * |(t : ℝ) - s| := by
  apply characteristicRadiusPhase_time_modulus (fun t : Icc a b => (t : ℝ))
    (fun t => P.originalAncientChartRadius σ K t x) (by positivity) hr _ t s
  intro t s
  simpa only [abs_sub_comm] using
    (P.original_ancient_chart_radius_sq_time full hH σ K hab band x s t).1

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
