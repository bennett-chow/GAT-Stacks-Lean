/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalRadiusAtTrajectoryEndpoint
import RicciFlow.VolumeDichotomy.ClosedOriginalBandEntropyRadius

/-! # Smoothness of finite trajectory endpoints detected on the original rows

One radius floor works for the full sequence of approaching poles. The row
at which that floor first holds may depend on the pole. The diagonal uses
the same comparison and keeps this inequality at every selected point.
-/
noncomputable section
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal Manifold ContDiff
universe u v
namespace RicciFlow.VolumeDichotomy
/-- A uniform lower bound for the earlier-time band entropy at poles
approaching a finite trajectory endpoint forces regularity at that endpoint
on the original stable selection. The initial row may depend on the pole. -/
theorem exists_original_smooth_endpoint_threshold_from_band_entropy
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] (N : Type u) [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
      (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
      (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (_ : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (_ : StrictMono σ)
    (_ : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full hH (σ ∘ κ) = P.originalSelectedSmoothLocus full hH σ)
    (z : (P.originalOpenPairs none).flow.SpaceTime)
    (zs : ℕ → (P.originalOpenPairs none).flow.SpaceTime) (_ : Tendsto zs atTop (𝓝 z))
    (xs : ∀ _j k : ℕ, (P.originalOpenPairs (some (σ k))).flow.SpaceTime)
    (_ : ∀ j, let X := extend (P := fun o => P.originalOpenPairs (o.map σ)) (zs j) (xs j)
      (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) ∅)
    (t α β : ℝ), (∀ j, ((zs j).time : ℝ) = t) → α < β → β < t →
      ∀ m : ℕ → ℝ → ℝ,
      (∀ j s, s ∈ Icc α β → Tendsto (fun i => pointedNashEntropy (P.metric (σ i))
        (heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
          (P.ricciFlow (σ i)).locallySmooth) s (xs j i).time (xs j i).point.val)
        atTop (𝓝 (m j s))) →
      (∀ j, (β-α) * (-ε/2) ≤ ∫ s in Icc α β, m j s) →
      z ∈ P.originalSelectedSmoothLocus full hH σ := by
  obtain ⟨ε, pos, floor⟩ := exists_original_radius_floor_from_band_nash_entropy E N
  refine ⟨ε, pos, ?_⟩
  intro h L hh Q P full hH hpole σ hσ stable z zs lim xs conv t α β slice lt before m limits high
  refine P.original_smooth_endpoint_of_uniform_positive_radius full hH hpole σ hσ stable
    z zs lim xs conv (mul_pos pos (half_pos (Real.sqrt_pos.mpr (sub_pos.mpr before)))) ?_
  intro j
  have poleTime : Tendsto (fun k => ((xs j k).time : ℝ)) atTop (𝓝 t) := by
    rw [← slice j]
    exact (conv j).1
  exact floor P σ hσ.tendsto_atTop (fun k => (xs j k).time) (fun k => (xs j k).point.val)
    poleTime lt before (.of_forall fun k => (xs j k).time.2.2.2)
    (m j) (limits j) (high j)

end RicciFlow.VolumeDichotomy
