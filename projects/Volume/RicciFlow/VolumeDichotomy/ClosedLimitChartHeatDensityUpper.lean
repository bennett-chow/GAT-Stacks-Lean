/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientMovingPoleKernel
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryActualCompactPoles
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectorySourceKernelCap

/-! # A global earlier-variable cap for the actual comparison-limit kernel

Bamler III v2, `Lem_limit_HK_bound(a)` and `eq_general_fs_bounds`.
The original closed Nash floor supplies the scalar cap, before every pole
in the compact family and every earlier spatial point. Actual smooth kernel
comparison then passes that cap to the limit. This proves a density bound;
integrability, tails and ordinary shell-volume costs are separate inputs.
-/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

private def heatDensityOpenAnchor (k : ℕ) : (P.originalOpenPairs (some k)).flow.SpaceTime := by
  classical
  let t : (P.originalOpenPairs (some k)).times := ⟨-1 / 2, by
    change (-((P.depth k : ℝ) + 1) < -1 / 2 ∧ -1 / 2 < h) ∧
      (-((P.depth k : ℝ) + 1) ≤ -1 / 2 ∧ -1 / 2 ≤ h)
    have hd := Nat.cast_nonneg (α := ℝ) (P.depth k)
    constructor <;> constructor <;> linarith⟩
  exact ⟨t, Classical.choice ((P.originalOpenPairs (some k)).nonempty_slice t)⟩

/-- One cap controls the actual physical limit density at every point of
any earlier comparison member. It is chosen before the pole in A, the age,
the earlier member and its spatial point; in particular it is independent
of every later choice of cutoff radius. No kernel-pair convergence premise
is supplied by the caller. -/
theorem original_chart_compact_poles_heat_density_upper
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h) (hdim : Module.finrank ℝ E = 4)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (Kp : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (s : Kp.lim.times) (A : Set Kp.lim.Carrier) (hA : IsCompact A)
    {α : ℝ} (hα : 0 < α) (β : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ Ke : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅,
      ∀ p ∈ A, ∀ ρ ∈ Icc α (β : ℝ),
      ∀ ht : (s : ℝ) - ρ ^ 2 ∈ interior Ke.lim.times, ∀ y : Ke.lim.Carrier,
        (P.originalOpenPairs none).flow.regularPartHeatKernel (Kp.lim.toSpaceTime (p, s))
          (Ke.lim.toSpaceTime (y, ⟨_, interior_subset ht⟩)) ≤ C := by
  classical
  obtain ⟨R, hR, hloc⟩ :=
    P.eventually_original_chart_compact_poles_in_terminal_ball full hH hterminal σ hσ Kp s A hA
  let R' : ℝ≥0 := R + 2 * β + 1
  have hRR' : R ≤ R' := by
    dsimp only [R']
    exact (le_add_of_nonneg_right (show 0 ≤ 2 * β from bot_le)).trans
      (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ 1 from bot_le))
  have hR' : 1 ≤ R' := hR.trans hRR'
  have hβ : (β : ℝ) ≤ (R' : ℝ) / 2 := by
    dsimp only [R']
    push_cast
    nlinarith [NNReal.coe_nonneg R]
  obtain ⟨C, hC, hcap⟩ := P.eventually_original_terminal_ball_kernel_cap hdim hR' hα
  refine ⟨C, hC, ?_⟩
  intro Ke p hp ρ hρ ht y
  let x := Kp.lim.toSpaceTime (p, s)
  let xs (i : ℕ) : (P.originalOpenPairs (some (σ i))).flow.SpaceTime :=
    if hs : (s : ℝ) ∈ (Kp.chart i).times then
      (Kp.chart i).toSpaceTime (Kp.toCarrier i p, ⟨s, hs⟩)
    else P.heatDensityOpenAnchor (σ i)
  have hCI : ConvergesIff (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅ Kp.lim Kp.chart Kp.toCarrier :=
    ConvergesIff.reindex_congr
      (show (Option.map σ ∘ Option.map id) = Option.map σ from by
        funext o; cases o <;> rfl) HEq.rfl HEq.rfl HEq.rfl
      (Kp.converges_iff id strictMono_id)
  let X : ∀ o : Option ℕ, (P.originalOpenPairs (o.map σ)).flow.SpaceTime := fun o => match o with
    | none => x
    | some i => xs i
  have hx : (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅ := by
    apply (hCI p s xs).mpr
    refine ⟨fun _ => (p, (s : ℝ)), ?_, tendsto_const_nhds⟩
    filter_upwards [Kp.eventually_embedding] with i hi
    have hs := hi.1 s.2
    refine ⟨hs, s.2, ?_⟩
    dsimp only [xs]
    rw [dite_eq_left hs]
  have H := P.original_strict_past_actual_kernel_smooth_before_moving_pole
    full hH σ hσ Ke x xs ∅ hx
  have hρpos : 0 < ρ := hα.trans_le hρ.1
  have hts : (s : ℝ) - ρ ^ 2 < s := sub_lt_self _ (sq_pos_of_pos hρpos)
  have hlim : Tendsto (fun i => SmoothConvergence.pullFun (Ke.chart i) (Ke.toCarrier i) (fun z =>
      heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
        (P.ricciFlow (σ i)).locallySmooth (xs i).point.val (xs i).time z.point.val z.time)
        ((s : ℝ) - ρ ^ 2, y)) atTop
      (𝓝 ((P.originalOpenPairs none).flow.regularPartHeatKernel x
        (Ke.lim.toSpaceTime (y, ⟨_, interior_subset ht⟩)))) := by
    simpa only [SmoothConvergence.pullFun, dite_eq_left (interior_subset ht), id_eq,
      Option.map_none] using
      H.1.tendsto_at (show ((s : ℝ) - ρ ^ 2, y) ∈ _ from ⟨ht, hts⟩)
  apply le_of_tendsto hlim
  filter_upwards [hloc, hσ.tendsto_atTop.eventually hcap, Ke.eventually_embedding]
    with i hi hc he
  obtain ⟨hb, hs, hmem⟩ := hi
  obtain ⟨hb', hc⟩ := hc
  let z := P.originalOpenPoint (some (σ i))
    ((Kp.chart i).toSpaceTime (Kp.toCarrier i p, ⟨s, hs⟩))
  have hz : z ∈ (P.poleRows (some (σ i))).flow.parabolicBall (P.terminalRow (σ i)) R' hb' := by
    rw [← starBall_eq_parabolicBall (x := P.terminalRow (σ i)) (r := R') hb']
    exact starBall_mono hRR' hb' (mem_iUnion.mpr ⟨hb, hmem p hp⟩)
  have he' := he.1 (interior_subset ht)
  have cap := hc z hz ρ ⟨hρ.1, hρ.2.trans hβ⟩
    (((Ke.chart i).slice ⟨(s : ℝ) - ρ ^ 2, he'⟩ (Ke.toCarrier i y)).val)
  simp only [SmoothConvergence.pullFun, dite_eq_left he']
  have hxs : xs i = (Kp.chart i).toSpaceTime (Kp.toCarrier i p, ⟨s, hs⟩) := by
    dsimp only [xs]
    rw [dite_eq_left hs]
  rw [hxs]
  exact cap

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
