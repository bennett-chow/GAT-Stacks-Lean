/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.WitnessChartBoundsBelow

/-! # Two-sided witness-chart windows inside a prescribed open interval

The scale and positive volume floor are chosen once, before the source index.
Both time margins are retained; no common future lifetime is assumed.
-/
noncomputable section
open Set Filter Topology
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- A nonterminal smooth-convergence witness has actual source charts with one
scale and volume floor whose full closed time windows lie in any prescribed
open interval about the limiting time. -/
theorem closedSmoothWitness_chart_bounds_in_window
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A} {H : ℝ≥0}
    {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
    {hc : RegularPartsCompatible P} {z : (P none).flow.SpaceTime}
    (setting : Setting P C J H) (w : Witness C J hI hIn hc z)
    (later : ∃ s ∈ I none, (z.time : ℝ) < s) {a b : ℝ} (inside : (z.time : ℝ) ∈ Ioo a b) :
    ∃ r α : ℝ, 0 < r ∧ 0 < α ∧ ∀ᶠ k in atTop,
      ∃ (φ : (P (some k)).flow.RegularChart) (y : φ.Carrier)
        (ht : ((w.point k).time : ℝ) ∈ φ.times),
        φ.dim ≤ ⌊(H : ℝ) / 4⌋₊ ∧ φ.toSpaceTime (y, ⟨_,ht⟩) = w.point k ∧
        (φ.toChartFlow y (w.point k).time).Bounds r α ∧
        Icc (((w.point k).time : ℝ)-r^2) ((w.point k).time+r^2) ⊆
          φ.openTimes ∩ Ioo a b := by
  obtain ⟨δ₀, positiveδ₀, sourceWindow⟩ := setting.exists_eventually_Icc_subset_times w later
  obtain ⟨β, positiveβ, volumes⟩ := w.exists_eventually_ofReal_le_regularBallVolume
  let δ := min δ₀ (min (((z.time : ℝ)-a)/4) ((b-(z.time : ℝ))/4))
  have positiveδ : 0 < δ := lt_min positiveδ₀
    (lt_min (div_pos (sub_pos.mpr inside.1) (by norm_num))
      (div_pos (sub_pos.mpr inside.2) (by norm_num)))
  have small : δ ≤ δ₀ := min_le_left _ _
  have leftMargin : δ ≤ ((z.time : ℝ)-a)/4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have rightMargin : δ ≤ (b-(z.time : ℝ))/4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have fullWindow : ∀ᶠ k in atTop,
      Icc (((w.point k).time : ℝ)-δ) ((w.point k).time+δ) ⊆ (P (some k)).times := by
    filter_upwards [sourceWindow] with k hk
    exact (Icc_subset_Icc (by linarith) (by linarith)).trans hk
  let r := min (w.scale/2) (Real.sqrt (δ/2))
  have positiveR : 0 < r := lt_min (half_pos w.scale_pos) (Real.sqrt_pos.mpr (half_pos positiveδ))
  have radius : r ≤ w.scale/2 := min_le_left _ _
  have timeRadius : r^2 < δ := by
    have bound := pow_le_pow_left₀ positiveR.le
      (min_le_right (w.scale/2) (Real.sqrt (δ/2))) 2
    rw [Real.sq_sqrt (half_pos positiveδ).le] at bound
    linarith
  let dimensions := Finset.range (⌊(H : ℝ)/4⌋₊+1)
  have nonempty : dimensions.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let α := dimensions.inf' nonempty fun d =>
    ChartRealization.ballVolumeConstant d w.scale β (r/2)
  have positiveα : 0 < α := (Finset.lt_inf'_iff nonempty).mpr fun d _ =>
    ChartRealization.ballVolumeConstant_pos d w.scale_pos positiveβ (half_pos positiveR)
  have charts := w.eventually_exists_chart_bounds_window_of setting fullWindow positiveβ volumes
    positiveR radius timeRadius
  have near := w.converges.1.eventually
    (Ioo_mem_nhds (show (z.time : ℝ)-δ < z.time by linarith)
      (show (z.time : ℝ) < z.time+δ by linarith))
  refine ⟨r,α,positiveR,positiveα,?_⟩
  filter_upwards [charts,near] with k hk close
  change ((z.time : ℝ)-δ < (w.point k).time ∧
    ((w.point k).time : ℝ) < z.time+δ) at close
  obtain ⟨d, hd, φ, dim, y, ht, actual, bounds, times⟩ := hk
  have bounds' := (ChartFlow.bounds_cast dim _).mp bounds
  refine ⟨φ,y,ht,?_,actual,?_,?_⟩
  · rw [dim]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  · exact ⟨bounds'.isRicciFlowOn,bounds'.isCompact_closure,bounds'.curvature,
      (ENNReal.ofReal_le_ofReal (Finset.inf'_le _ hd)).trans bounds'.volume⟩
  · intro q hq
    have actualTime := times hq
    change ((w.point k).time : ℝ)-r^2 ≤ q ∧ q ≤ (w.point k).time+r^2 at hq
    refine ⟨actualTime,?_,?_⟩
    · linarith only [hq.1,close.1,timeRadius,leftMargin,inside.1]
    · linarith only [hq.2,close.2,timeRadius,rightMargin,inside.2]

end RicciFlow.VolumeDichotomy
