/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalNashFromDistinguishedPotential
import RicciFlow.VolumeDichotomy.ClosedCommonSourceTerminalBallForWindow

/-! # One terminal window for converging distinguished-potential sublevels -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The terminal window is chosen before the physical pole, chart or subsequence.
Pointwise convergence of the actual distinguished potential spends only unit
slack; no bound on the original representatives is assumed. -/
theorem potential_sublevel_in_one_terminal_window
    (dim : 2 ≤ Module.finrank ℝ E) (full : Q.times = Iic h)
    (pole : Q.HasSingletonSlice h)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (A C : ℝ) :
    ∃ (s : Iio h) (D : ℝ≥0), ∀ (σ : ℕ → ℕ) (_hσ : StrictMono σ)
      (X : ∀ o : Option ℕ, (P.originalOpenPairs (o.map σ)).flow.SpaceTime),
      (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) ∅ →
      (h - A ≤ ((X none).time : ℝ)) →
      ∀ v ≤ C, Tendsto (fun i => kernelPotential (P.metric (σ i)) (P.originalKernel (σ i))
        (X (some i)).time h (P.pole (σ i)) (X (some i)).point.val) atTop (𝓝 v) →
      (⟨⟨(X none).time, (X none).time.2.1⟩, (X none).point⟩ :
        (closedLimitStrictPast Q full).SpaceTime) ∈ closedPastPoleCoverWindow Q full p s D := by
  obtain ⟨R, Y, hR, hY, rows⟩ :=
    P.eventually_localize_original_potential_sublevel_and_bound_nash dim (A + 1) 1 (C + 1)
  let m : ℝ≥0 := R ^ 2 + 1
  have hm : 0 < m := by dsimp only [m]; positivity
  let s : Iio h := ⟨h - m, sub_lt_self _ (NNReal.coe_pos.mpr hm)⟩
  refine ⟨s, R + 1, ?_⟩
  intro σ hσ X conv lower v hv pot
  let top (o : Option ℕ) := P.terminalPoles full p (o.map σ)
  let w (o : Option ℕ) := P.originalOpenPoint (o.map σ) (X o)
  have topConv : (P.comparison.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (top o).time) (fun o => (top o).point) ∅ := by
    have e := P.terminalPoles_converge full p pole
    exact ⟨e.1.comp hσ.tendsto_atTop,
      fun a b hab => (e.2 a b hab).comp_strictMono hσ⟩
  have wc := P.original_strict_past_point_converges σ hσ X conv
  have band : ∀ᶠ i in atTop, ((w (some i)).time : ℝ) ∈ Ico (h - (A + 1)) h := by
    have ht : ((w none).time : ℝ) ∈ Ioo (h - (A + 1)) h :=
      ⟨by change h - (A + 1) < ((X none).time : ℝ); linarith,
        (X none).time.2.1⟩
    exact (wc.1.eventually (isOpen_Ioo.mem_nhds ht)).mono fun _ hi => ⟨hi.1.le, hi.2⟩
  have cap : ∀ᶠ i in atTop, kernelPotential (P.metric (σ i)) (P.originalKernel (σ i))
      (X (some i)).time h (P.pole (σ i)) (X (some i)).point.val ≤ C + 1 :=
    (pot.eventually (gt_mem_nhds (by linarith : v < C + 1))).mono fun _ hi => hi.le
  have source : ∀ᶠ i in atTop, ∃ hb : h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some (σ i))).times,
      w (some i) ∈ (P.poleRows (some (σ i))).flow.parabolicBall (P.terminalRow (σ i)) R hb := by
    filter_upwards [hσ.tendsto_atTop.eventually rows, band, cap] with i hi hb hc
    obtain ⟨base, all⟩ := hi
    exact ⟨base, (all (w (some i)) hb hc).1⟩
  have lim := mem_parabolicNeighborhood_of_pointConverges_of_frequently_mem
    (P.converges.comp_strictMono hσ) (full.symm ▸ ordConnected_Iic) top w topConv wc
    (show R < R + 1 by exact lt_add_of_pos_right _ zero_lt_one)
    (show R ^ 2 < m by exact lt_add_of_pos_right _ zero_lt_one) le_rfl
    (full.ge (sub_le_self _ m.coe_nonneg)) source.frequently
  obtain ⟨hlo, _, cost⟩ := lim
  exact ⟨hlo, cost⟩
end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
