/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelectedOriginalPositiveRadius
import RicciFlow.VolumeDichotomy.ClosedPresentationCoverTransfer

/-! # One source terminal ball for every representative of a localized limit point -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)


/-- Fixing the limit terminal window fixes a single enlarged source ball for all
strict-past points of the window and all of their convergent original representatives.
The tail can depend on the representative and its increasing row selection. -/
theorem common_source_terminal_ball_for_limit_window
    (full : Q.times = Iic h) (pole : Q.HasSingletonSlice h)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (A : ℝ≥0) :
    ∃ R : ℝ≥0, 1 ≤ R ∧ ∀ (σ : ℕ → ℕ) (_ : StrictMono σ)
      (X : ∀ o : Option ℕ, (P.originalOpenPairs (o.map σ)).flow.SpaceTime),
      (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) ∅ →
      (⟨⟨(X none).time, (X none).time.2.1⟩, (X none).point⟩ :
          (closedLimitStrictPast Q full).SpaceTime) ∈ closedPastPoleCoverWindow Q full p s A →
      ∀ᶠ k in atTop, ∃ hb : h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some (σ k))).times,
        P.originalOpenPoint (some (σ k)) (X (some k)) ∈
          (P.poleRows (some (σ k))).flow.parabolicBall (P.terminalRow (σ k)) R hb := by
  let T : ℝ≥0 := ⟨h - s, sub_nonneg.mpr s.2.le⟩
  let R : ℝ≥0 := A + T + 2
  have hR : 1 ≤ R := (show (1 : ℝ≥0) ≤ 2 by norm_num).trans (le_add_of_nonneg_left zero_le)
  have wide : A + T < R := lt_add_of_pos_right _ (by norm_num : (0 : ℝ≥0) < 2)
  have AR : A < R := (le_add_of_nonneg_right zero_le).trans_lt wide
  have TR : T < R := (le_add_of_nonneg_left zero_le).trans_lt wide
  have RR : R ≤ R ^ 2 := by simpa only [mul_one, pow_two] using
      mul_le_mul_of_nonneg_left hR (zero_le : (0 : ℝ≥0) ≤ R)
  refine ⟨R, hR, ?_⟩
  intro σ mono X conv inside
  let top (o : Option ℕ) := P.terminalPoles full p (o.map σ)
  let w (o : Option ℕ) := P.originalOpenPoint (o.map σ) (X o)
  have topConv : (P.comparison.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (top o).time) (fun o => (top o).point) ∅ := by
    have e := P.terminalPoles_converge full p pole
    exact ⟨e.1.comp mono.tendsto_atTop, fun a b hab => (e.2 a b hab).comp_strictMono mono⟩
  have depth : Tendsto (fun k => (P.depth (σ k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp mono.tendsto_atTop)
  have source : ∀ᶠ k in atTop, h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some (σ k))).times := by
    filter_upwards [depth.eventually (eventually_ge_atTop ((R : ℝ) ^ 2 - h))] with k hk
    change -((P.depth (σ k) : ℝ) + 1) ≤ h - (R ^ 2 : ℝ≥0) ∧ h - (R ^ 2 : ℝ≥0) ≤ h
    rw [NNReal.coe_pow]
    exact ⟨by linarith, sub_le_self _ (sq_nonneg _)⟩
  have upper : ∀ᶠ k in atTop, ((w (some k)).time : ℝ) ≤ h + (R ^ 2 : ℝ≥0) :=
    .of_forall fun k => ((P.rowGreatest (σ k)).2 (w (some k)).time.property).trans
      (le_add_of_nonneg_right (NNReal.coe_nonneg _))
  exact eventually_mem_parabolicNeighborhood_of_pointConverges_of_eventually_time_le
    (P.converges.comp_strictMono mono) (full.symm ▸ ordConnected_Iic) top w topConv
    (P.original_strict_past_point_converges σ mono X conv) AR (TR.trans_le RR)
    (full.ge (sub_le_self _ T.coe_nonneg)) (full.ge (sub_le_self _ (NNReal.coe_nonneg _)))
    source upper ((mem_closedPastPoleCoverWindow_iff Q full p s A _).mp inside)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
