/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalBandEntropyRadius
import RicciFlow.VolumeDichotomy.ClosedOriginalSmoothRadiusExtraction
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Regularity of a moving pole from its physical band entropy -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- A small averaged deficit at a fixed positive lag puts the limit pole in the
smooth comparison locus of those same selected rows. The physical closed kernels
supply monotonicity in the earlier time, and the original radius bound applies at
the right endpoint of the band. The threshold precedes the choice of any pole. -/
theorem exists_original_smoothness_threshold_for_band_nash_entropy
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] (N : Type u) [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
      (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
      (full : Q.times = Iic h) (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
      (_ : Q.HasSingletonSlice h) (z : (P.originalOpenPairs none).flow.SpaceTime)
      (X : ∀ o, (P.poleRows o).flow.SpaceTime), X none = P.originalOpenPoint none z →
      P.comparison.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅ →
      ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ α β : ℝ, α < β → β < ((X none).time : ℝ) →
      ∀ m : ℝ → ℝ,
      (∀ s ∈ Icc α β, Tendsto (fun i => pointedNashEntropy (P.metric (σ i))
        (heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
          (P.ricciFlow (σ i)).locallySmooth) s (X (some (σ i))).time (X (some (σ i))).point.val)
        atTop (𝓝 (m s))) →
      (β - α) * (-ε / 2) ≤ ∫ s in Icc α β, m s →
      z ∈ P.originalSelectedSmoothLocus full conc σ := by
  obtain ⟨ε, pos, reg⟩ := exists_original_radius_floor_from_band_nash_entropy E N
  refine ⟨ε, pos, ?_⟩
  intro h L hh Q P full conc hpole z X eq conv σ hσ α β hαβ before m limit average
  let T (i : ℕ) : ℝ := (X (some (σ i))).time
  let x (i : ℕ) : N := (X (some (σ i))).point.val
  let t : ℝ := (X none).time
  have time : Tendsto T atTop (𝓝 t) :=
    ((P.comparison.pointConvergesWithin_iff _ _ _).mp conv).1.comp hσ.tendsto_atTop
  have ceiling : ∀ᶠ i in atTop, T i ≤ h := .of_forall fun i => (X (some (σ i))).time.2.2
  have floor := reg P σ hσ.tendsto_atTop T x time hαβ before ceiling m limit average
  apply P.original_selected_smooth_of_positive_original_subsequence full conc hpole z X eq conv σ hσ
    (mul_pos pos (half_pos (Real.sqrt_pos.mpr (sub_pos.mpr before))))
  exact floor

end RicciFlow.VolumeDichotomy
