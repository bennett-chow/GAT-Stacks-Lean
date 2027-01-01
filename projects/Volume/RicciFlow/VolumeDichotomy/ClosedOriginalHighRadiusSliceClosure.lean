/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal
import RicciFlow.VolumeDichotomy.ClosedFixedSliceFrequentDiagonal
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartRadius
import RicciFlow.VolumeDichotomy.ClosedSelectedOriginalPositiveRadius

/-! # Fixed-time accumulation of the physical high-radius locus -/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The ambient metric closure on a strict-past slice of a uniformly
positive chart-radius set belongs to the same stable smooth locus. The
radius is only a limsup along the physical rows at each observed point. -/
theorem original_smooth_locus_contains_high_radius_slice_closure
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hpole : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full hH (σ ∘ κ) = P.originalSelectedSmoothLocus full hH σ)
    (τ : (P.originalOpenPairs none).times) {l : ℝ} (hl : 0 < l) :
    let F := (P.originalOpenPairs none).flow
    let S : Set (F.Slice τ) := {y | ∃ (K : ConvergenceChart
      (fun o => P.originalOpenPairs (o.map σ)) (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (p : K.lim.Carrier) (ht : τ.val ∈ K.lim.times), K.lim.slice ⟨τ, ht⟩ p = y ∧
        ENNReal.ofReal l < P.originalAncientChartRadius σ K τ p}
    closure S ⊆ {y | (⟨τ, y⟩ : F.SpaceTime) ∈ P.originalSelectedSmoothLocus full hH σ} := by
  intro F S y hy
  obtain ⟨v, hv, lim⟩ := mem_closure_iff_seq_limit.mp hy
  choose K p ht same above using hv
  let zs (j : ℕ) := (K j).lim.toSpaceTime (p j, ⟨τ, ht j⟩)
  let z : F.SpaceTime := ⟨τ, y⟩
  have hacc : IsLeftAccumulationTime (P.originalOpenPairs none).times τ.val :=
    isLeftAccumulationTime_of_Ioo_subset (a := τ.val - 1) (by linarith)
      (fun q hq => (P.originalOpenPairs_times full none).ge (hq.2.trans τ.property.1))
  have convergence : Tendsto zs atTop (𝓝 z) := by
    apply (((F.continuous_sliceInclusion τ hacc).tendsto y).comp lim).congr
    intro j
    change (⟨τ, v j⟩ : F.SpaceTime) = ⟨τ, (K j).lim.slice ⟨τ, ht j⟩ (p j)⟩
    rw [same j]
  choose xs rows times radius using fun j =>
    P.original_chart_radius_open_representatives full σ hσ (K j) (p j) ⟨τ, ht j⟩
  let G (j k : ℕ) := ENNReal.ofReal l ≤ curvatureRadius (toSolutionOn (P.metric (σ k))
    (closedPoleSlab (P.depth (σ k)) h hh)) (xs j k).point.val (xs j k).time
  have freq (j : ℕ) : ∃ᶠ k in atTop, ((xs j k).time : ℝ) = z.time ∧ G j k := by
    have hi := frequently_lt_of_lt_limsup (by isBoundedDefault) ((above j).trans_eq (radius j).symm)
    exact (hi.and_eventually (times j)).mono fun k hk => ⟨hk.2, hk.1.le⟩
  obtain ⟨φ, κ, _, hκ, selected, points⟩ := closed_fixed_slice_diagonal_of_frequent_rows
    (P := fun o => P.originalOpenPairs (o.map σ)) (P.originalOpenComparison.reindex (Option.map σ))
    ((P.original_strict_past_setting full hH).ordConnected_times none) z zs convergence
      xs rows G freq
  let ys j := xs (φ j) (κ j)
  let Y := extend (P := fun o => P.originalOpenPairs (o.map (σ ∘ κ))) z ys
  have conv : (P.originalOpenComparison.reindex (Option.map (σ ∘ κ))).PointConvergesWithin
      (fun o => (Y o).time) (fun o => (Y o).point) ∅ :=
    (pointConvergesWithin_reindex_map_map_iff (C := P.originalOpenComparison) z ys).mp points
  change z ∈ P.originalSelectedSmoothLocus full hH σ
  rw [← stable κ hκ]
  exact P.original_selected_smooth_of_convergent_positive_radius_rows full hH hpole (σ ∘ κ)
    (hσ.comp hκ) Y conv hl (.of_forall selected)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
