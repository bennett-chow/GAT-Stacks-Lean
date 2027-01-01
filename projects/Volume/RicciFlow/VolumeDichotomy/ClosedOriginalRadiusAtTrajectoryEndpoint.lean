/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelectedOriginalPositiveRadius
import RicciFlow.VolumeDichotomy.ClosedOriginalStableSmoothLocus
import RicciFlow.Bamler.MetricFlow.PointConvergenceDiagonal

/-! # Smoothness of finite trajectory endpoints detected on the original rows

One radius floor works for the full sequence of approaching poles. The row
at which that floor first holds may depend on the pole. The diagonal uses
the same comparison and keeps this inequality at every selected point.
-/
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

/-- On the stable selected locus, a limit of physical points admitting one
uniform positive source radius belongs to the same smooth locus. -/
theorem original_smooth_endpoint_of_uniform_positive_radius
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hpole : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full hH (σ ∘ κ) = P.originalSelectedSmoothLocus full hH σ)
    (z : (P.originalOpenPairs none).flow.SpaceTime)
    (zs : ℕ → (P.originalOpenPairs none).flow.SpaceTime) (lim : Tendsto zs atTop (𝓝 z))
    (xs : ∀ _j k : ℕ, (P.originalOpenPairs (some (σ k))).flow.SpaceTime)
    (conv : ∀ j, let X := extend (P := fun o => P.originalOpenPairs (o.map σ)) (zs j) (xs j)
      (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) ∅) {l : ℝ} (hl : 0 < l)
    (radius : ∀ j, ∀ᶠ k in atTop, ENNReal.ofReal l ≤
      curvatureRadius (toSolutionOn (P.metric (σ k)) (closedPoleSlab (P.depth (σ k)) h hh))
        (xs j k).point.val (xs j k).time) : z ∈ P.originalSelectedSmoothLocus full hH σ := by
  let C := P.originalOpenComparison.reindex (Option.map σ)
  let floor (j k : ℕ) := ENNReal.ofReal l ≤ curvatureRadius
    (toSolutionOn (P.metric (σ k)) (closedPoleSlab (P.depth (σ k)) h hh))
    (xs j k).point.val (xs j k).time
  obtain ⟨φ, κ, _, hκ, good, diagonal⟩ := exists_pointConvergesWithin_diagonal
    (P := fun o => P.originalOpenPairs (o.map σ)) C
    ((P.original_strict_past_setting full hH).ordConnected_times none) z zs lim xs conv floor radius
  let ys j := xs (φ j) (κ j)
  let Y := extend (P := fun o => P.originalOpenPairs (o.map (σ ∘ κ))) z ys
  have hy : (P.originalOpenComparison.reindex (Option.map (σ ∘ κ))).PointConvergesWithin
      (fun o => (Y o).time) (fun o => (Y o).point) ∅ :=
    (pointConvergesWithin_reindex_map_map_iff (C := P.originalOpenComparison) z ys).mp diagonal
  rw [← stable κ hκ]
  exact P.original_selected_smooth_of_convergent_positive_radius_rows full hH hpole (σ ∘ κ)
    (hσ.comp hκ) Y hy hl (.of_forall good)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
