/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryActualCompactPoles
import RicciFlow.VolumeDichotomy.ClosedOriginalPointNashUniform
import RicciFlow.VolumeDichotomy.ClosedPresentationSmoothBalls

/-! # A common original Nash floor for a prescribed chart compact -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal ENNReal
attribute [local instance] borelOf
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- One true original-row Nash floor is chosen before the prescribed embedded
pole in a chart compact and every positive physical heat age up to H₀. The
original rows, embeddings, pole time, kernel and entropy reference are retained. -/
theorem eventually_original_chart_compact_poles_nash_floor
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (s : K.lim.times) (A : Set K.lim.Carrier) (hA : IsCompact A)
    {H₀ : ℝ} (hH₀ : 0 < H₀) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ᶠ i in atTop,
      ∃ hs : (s : ℝ) ∈ (K.chart i).times, ∀ p ∈ A, ∀ ℓ ∈ Ioc (0 : ℝ) H₀,
        -Y ≤ pointedNashEntropy (P.metric (σ i)) (P.originalKernel (σ i))
          ((s : ℝ) - ℓ) s ((K.chart i).slice ⟨s, hs⟩ (K.toCarrier i p)).val := by
  obtain ⟨R, hR, hloc⟩ := P.eventually_original_chart_compact_poles_in_terminal_ball
    full hH hterminal σ hσ K s A hA
  let β : ℝ≥0 := ⟨Real.sqrt H₀, (Real.sqrt_pos.mpr hH₀).le⟩
  let R' : ℝ≥0 := R + 2 * β + 1
  have hRR' : R ≤ R' := by
    dsimp only [R']
    exact (le_add_of_nonneg_right (show 0 ≤ 2 * β from bot_le)).trans
      (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ 1 from bot_le))
  have hβ : (β : ℝ) ≤ (R' : ℝ) / 2 := by
    dsimp only [R']
    push_cast
    nlinarith [NNReal.coe_nonneg R]
  obtain ⟨Y, hY, hfloor⟩ := P.eventually_original_terminal_ball_nash_floor (hR.trans hRR')
  refine ⟨Y, hY, ?_⟩
  filter_upwards [hloc, hσ.tendsto_atTop.eventually hfloor] with i hi hNk
  obtain ⟨hb, hs, hmem⟩ := hi
  obtain ⟨hb', hNk⟩ := hNk
  refine ⟨hs, ?_⟩
  intro p hp ℓ hℓ
  let z := P.originalOpenPoint (some (σ i))
    ((K.chart i).toSpaceTime (K.toCarrier i p, ⟨s, hs⟩))
  have hz : z ∈ (P.poleRows (some (σ i))).flow.parabolicBall
      (P.terminalRow (σ i)) R' hb' := by
    rw [← starBall_eq_parabolicBall (x := P.terminalRow (σ i)) (r := R') hb']
    exact starBall_mono hRR' hb' (mem_iUnion.mpr ⟨hb, hmem p hp⟩)
  have hρ : Real.sqrt ℓ ∈ Ioc (0 : ℝ) ((R' : ℝ) / 2) :=
    ⟨Real.sqrt_pos.mpr hℓ.1, (Real.sqrt_le_sqrt hℓ.2).trans hβ⟩
  have hh := hNk z hz (Real.sqrt ℓ) hρ
  change -Y ≤ pointedNashEntropy (P.metric (σ i)) (P.originalKernel (σ i))
    ((s : ℝ) - (Real.sqrt ℓ) ^ 2) s
    ((K.chart i).slice ⟨s, hs⟩ (K.toCarrier i p)).val at hh
  simpa only [Real.sq_sqrt hℓ.1.le] using hh

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
