/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCommonSourceTerminalBallForWindow

/-! # A common ordinary source-ball volume floor on a localized positive-radius set -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)


/-- Both the chart scale and the positive ordinary-volume lower bound are fixed
before the center and any extraction realizing its original curvature radius.
The charts pass through the actual representatives on those very rows. -/
theorem uniform_localized_source_chart_volume_at_prescribed_scale
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (A : ℝ≥0)
    {b l ρ : ℝ} (hl : 0 < l) (hρ : 0 < ρ)
    (hρl : (Module.finrank ℝ E : ℝ) * ρ < l)
    (hscale : (ρ / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2) (top : b + ρ ^ 2 < h) :
    ∃ α > 0, ∀ (σ : ℕ → ℕ) (_ : StrictMono σ)
      (X : ∀ o : Option ℕ, (P.originalOpenPairs (o.map σ)).flow.SpaceTime),
      (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) ∅ →
      (⟨⟨(X none).time, (X none).time.2.1⟩, (X none).point⟩ :
        (closedLimitStrictPast Q full).SpaceTime) ∈ closedPastPoleCoverWindow Q full p s A →
      ((X none).time : ℝ) ≤ b → ∀ᶠ k in atTop,
      ENNReal.ofReal l ≤ curvatureRadius
        (toSolutionOn (P.metric (σ k)) (closedPoleSlab (P.depth (σ k)) h hh))
        (X (some k)).point.val (X (some k)).time →
      ∃ (ψ : (P.originalOpenPairs (some (σ k))).flow.RegularChart) (y : ψ.Carrier)
        (ht : ((X (some k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (y, ⟨_, ht⟩) = X (some k) ∧ (ψ.toChartFlow y (X (some k)).time).Bounds ρ α ∧
        Icc (((X (some k)).time : ℝ) - ρ ^ 2) ((X (some k)).time + ρ ^ 2) ⊆ ψ.openTimes := by
  let n := Module.finrank ℝ E
  let q : ℝ := 1 / 2
  obtain ⟨R, hR, localize⟩ := P.common_source_terminal_ball_for_limit_window full hterminal p s A
  obtain ⟨Y, _, nash⟩ := P.eventually_original_terminal_ball_nash_floor hR
  let α := noncollapseVolumeConstant n * Real.exp (-Y) * (ρ / 2) ^ n
  refine ⟨α, mul_pos (mul_pos (noncollapseVolumeConstant_pos n) (Real.exp_pos _))
    (pow_pos (half_pos hρ) _), ?_⟩
  intro σ hσ X hx inside tb
  have hball := localize σ hσ X hx inside
  let w (o : Option ℕ) : (P.poleRows (o.map σ)).flow.SpaceTime :=
    P.originalOpenPoint (o.map σ) (X o)
  let t : ℝ := (X none).time
  have ht : t < h := (X none).time.2.1
  have hd : Tendsto (fun k => (P.depth (σ k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp hσ.tendsto_atTop)
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hq : 0 < q := by norm_num [q]
  have hN := (hσ.tendsto_atTop.eventually nash).and hball
  let a := t - q ^ 2 - ρ ^ 2 - 1
  have hwindow : Icc (t-ρ ^ 2) (t+ρ ^ 2) ⊆ Ioo a h := by
    intro u hu
    exact ⟨by dsimp only [a]; linarith [hu.1,sq_nonneg q],hu.2.trans_lt
      ((add_le_add tb (le_refl (ρ ^ 2))).trans_lt top)⟩
  have hminus := (hx.1.sub_const (ρ ^ 2)).eventually (isOpen_Ioo.mem_nhds
    (hwindow ⟨le_rfl, by linarith [sq_nonneg ρ]⟩))
  have hplus := (hx.1.add_const (ρ ^ 2)).eventually (isOpen_Ioo.mem_nhds
    (hwindow ⟨by linarith [sq_nonneg ρ], le_rfl⟩))
  have hbase := (hx.1.sub_const (q ^ 2)).eventually
    (isOpen_Ioi.mem_nhds (show a < t - q ^ 2 by dsimp only [a]; linarith [sq_nonneg ρ]))
  filter_upwards [hd.eventually (eventually_gt_atTop (-a)), hminus, hplus, hbase, hN]
    with k hk hm hp hb hn
  intro hr
  obtain ⟨⟨hbR, lower⟩, _, inBall⟩ := hn
  have he := lower (w (some k)) inBall q
    (show q ∈ Ioc (0 : ℝ) ((R : ℝ)/2) from ⟨hq, by dsimp only [q]; linarith⟩)
  let W := (P.originalOpenPairs (some (σ k))).times
  have W_eq : W = Ioo (-((P.depth (σ k) : ℝ) + 1)) h := P.originalOpenPairs_times full _
  have hleft (s : ℝ) (hs : s ∈ W) : ∃ v ∈ W, v < s := by
    obtain ⟨v, hav, hvs⟩ := exists_between (W_eq.le hs).1
    exact ⟨v, W_eq.ge ⟨hav, hvs.trans (W_eq.le hs).2⟩, hvs⟩
  have hbefore : ∀ s ∈ W, s < h := fun s hs => (W_eq.le hs).2
  have hs : Icc (((X (some k)).time : ℝ) - q ^ 2) (X (some k)).time ⊆ W := by
    intro s hsy
    exact W_eq.ge ⟨by linarith [hsy.1], hsy.2.trans_lt (hbefore _ (X (some k)).time.2)⟩
  have hwin : Icc (((X (some k)).time : ℝ) - ρ ^ 2) ((X (some k)).time + ρ ^ 2) ⊆ W := by
    intro s hsy
    exact W_eq.ge ⟨by linarith [hm.1, hsy.1], hsy.2.trans_lt hp.2⟩
  obtain ⟨_, ψ, y, htψ, _, hy, hbounds, htimes⟩ :=
    closed_original_window_source_chart_bounds_of_general_model hh (P.depth (σ k)) (P.metric (σ k))
      (P.ricciFlow (σ k)) (P.pole (σ k)) inter_subset_right
      ((P.original_strict_past_setting full hH).ordConnected_times (some (σ k))) hleft hbefore
      (X (some k)) hρ hscale hs (((ENNReal.ofReal_lt_ofReal_iff hl).mpr hρl).trans_le hr)
      hwin he
  exact ⟨ψ, y, htψ, hy, hbounds, htimes⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
