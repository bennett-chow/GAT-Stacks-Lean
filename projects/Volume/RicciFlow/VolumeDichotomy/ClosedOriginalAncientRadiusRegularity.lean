/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientPointConvergence
import RicciFlow.VolumeDichotomy.ClosedOriginalStandardModelChart
import RicciFlow.VolumeDichotomy.ClosedOriginalPointNash
import RicciFlow.VolumeDichotomy.ClosedOriginalOpenLeftChartBounds
import RicciFlow.VolumeDichotomy.ClosedOriginalChartBoundsSmoothness

/-! # Positive original curvature radii on the full strict-past comparison

At each interior point the fixed terminal ball supplies a common source
entropy bound. Its backward test interval and the two-sided curvature interval
both eventually lie inside the same expanding original row.
-/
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

/-- Uniformly positive radii of the converging original points put their limit
in the smooth set of the prescribed varying-domain comparison. -/
theorem original_strict_past_isSmoothAt_of_positive_radius
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h)
    (X : ∀ o, (P.originalOpenPairs o).flow.SpaceTime)
    (hx : P.originalOpenComparison.PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅)
    {l : ℝ} (hl : 0 < l) (hrad : ∀ᶠ k in atTop, ENNReal.ofReal l ≤
      curvatureRadius (toSolutionOn (P.metric k) (closedPoleSlab (P.depth k) h hh))
        (X (some k)).point.val (X (some k)).time)
    (hI : ∀ o, (P.originalOpenPairs o).times.OrdConnected)
    (hIn : ∀ o, (P.originalOpenPairs o).times.Nontrivial)
    (hc : RegularPartsCompatible P.originalOpenPairs) :
    IsSmoothAt P.originalOpenComparison ∅ hI hIn hc (X none) := by
  let w o := P.originalOpenPoint o (X o)
  let t : ℝ := (X none).time
  let n := Module.finrank ℝ E
  have ht : t < h := (X none).time.2.1
  have hd : Tendsto (fun k => (P.depth k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  have hw : P.comparison.PointConvergesWithin (fun o => (w o).time)
      (fun o => (w o).point) ∅ := by
    apply originalVaryingRows_pointConvergesWithin P.poleRows P.comparison
      P.originalOpenTimes_subset Iio_subset_Iic_self (fun o => (X o).time)
      (fun o => (X o).point) _ _ hx
    · exact fun _ hs => hs.2.trans ht
    · intro a b hab
      filter_upwards [hd.eventually (eventually_gt_atTop (-a))] with k hk s hs
      exact ⟨by change -((P.depth k : ℝ) + 1) < s; linarith [hs.1], (hab hs).2.trans ht⟩
  obtain ⟨R, hR, hball⟩ := P.exists_original_buffered_terminal_ball full hH hterminal w hw ht
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  let q : ℝ := 1 / 2
  have hq : 0 < q := by norm_num [q]
  obtain ⟨Y, hN⟩ := P.eventually_original_point_nash_lower_of_terminal_ball
    (fun k => w (some k)) hR (show q ∈ Ioc (0 : ℝ) ((R : ℝ)/2) from
      ⟨hq, by dsimp only [q]; linarith⟩) hball
  let a := t - q ^ 2 - 1
  have hat : a < t := by dsimp only [a]; linarith [sq_nonneg q]
  obtain ⟨ρ, hρ, hρl, hscale, hwindow⟩ :=
    exists_buffered_original_chart_scale hat ht (sq_pos_of_pos hq) hl n
  let α := noncollapseVolumeConstant n * Real.exp (-Y) * (ρ / 2) ^ n
  have hα : 0 < α := mul_pos (mul_pos (noncollapseVolumeConstant_pos n) (Real.exp_pos _))
    (pow_pos (half_pos hρ) _)
  have htop : ∃ s ∈ P.originalOpenTimes none, t < s := by
    obtain ⟨s, hts, hsh⟩ := exists_between ht
    exact ⟨s, hsh, hts⟩
  have hminus := (hx.1.sub_const (ρ ^ 2)).eventually (isOpen_Ioo.mem_nhds
    (hwindow ⟨le_rfl, by linarith [sq_nonneg ρ]⟩))
  have hplus := (hx.1.add_const (ρ ^ 2)).eventually (isOpen_Ioo.mem_nhds
    (hwindow ⟨by linarith [sq_nonneg ρ], le_rfl⟩))
  have hbase := (hx.1.sub_const (q ^ 2)).eventually
    (isOpen_Ioi.mem_nhds (show a < t - q ^ 2 by dsimp only [a]; linarith))
  apply original_isSmoothAt_of_eventually_chart_bounds X hx htop hρ hα
  filter_upwards [hd.eventually (eventually_gt_atTop (-a)), hminus, hplus, hbase, hrad, hN]
    with k hk hm hp hb hr he
  let W := (P.originalOpenPairs (some k)).times
  have W_eq : W = Ioo (-((P.depth k : ℝ) + 1)) h := P.originalOpenPairs_times full _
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
    closed_original_window_source_chart_bounds_of_general_model hh (P.depth k) (P.metric k)
      (P.ricciFlow k) (P.pole k) inter_subset_right (hI (some k)) hleft hbefore
      (X (some k)) hρ hscale hs (((ENNReal.ofReal_lt_ofReal_iff hl).mpr hρl).trans_le hr)
      hwin he
  exact ⟨ψ, y, htψ, hy, hbounds, htimes⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
