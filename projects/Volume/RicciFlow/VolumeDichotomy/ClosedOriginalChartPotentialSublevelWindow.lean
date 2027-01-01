/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPotentialSublevelWindow
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartDensity
import RicciFlow.VolumeDichotomy.ClosedRegularChartPositiveDensity
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # Actual chart potential sublevels occupy one terminal window -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A single actual terminal window contains the bounded-potential part of
EVERY prescribed strict-past chart. It is chosen before the chart or pole. -/
theorem original_chart_potential_sublevels_in_one_terminal_window
    (dim : 2 ≤ Module.finrank ℝ E) (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (pole : Q.HasSingletonSlice h)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (A C : ℝ) :
    ∃ (s : Iio h) (D : ℝ≥0), ∀ (σ : ℕ → ℕ) (_hσ : StrictMono σ)
      (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (t : ℝ) (ht : t ∈ interior K.lim.times) (y : K.lim.Carrier),
      t ∈ Ico (h - A) h →
      let R := P.originalOpenPairs none
      let hI := (P.original_strict_past_setting full hH).ordConnected_times none;
      -Real.log (pullFun K.lim id (nonterminalDensity hI R.conjugate) (t,y)) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (h-t)) ≤ C →
      (⟨⟨t, (P.originalOpenPairs_times full none).le
        (K.lim.times_subset (interior_subset ht))⟩,
        K.lim.slice ⟨t, interior_subset ht⟩ y⟩ :
        (closedLimitStrictPast Q full).SpaceTime) ∈ closedPastPoleCoverWindow Q full p s D := by
  classical
  obtain ⟨s,D,win⟩ := P.potential_sublevel_in_one_terminal_window dim full pole p A C
  refine ⟨s,D,?_⟩
  intro σ hσ K t ht y hband R hI cap
  let x := K.lim.toSpaceTime (y,⟨t,interior_subset ht⟩)
  let anchor (i : ℕ) : (P.originalOpenPairs (some (σ i))).flow.SpaceTime := by
    let times := (P.originalOpenPairs_nontrivial full (some (σ i))).nonempty
    let a := Classical.choose times
    have ha := Classical.choose_spec times
    exact ⟨⟨a,ha⟩,Classical.choice ((P.originalOpenPairs (some (σ i))).nonempty_slice ⟨a,ha⟩)⟩
  let xs (i : ℕ) : (P.originalOpenPairs (some (σ i))).flow.SpaceTime :=
    if hi : t ∈ (K.chart i).times then
      (K.chart i).toSpaceTime (K.toCarrier i y,⟨t,hi⟩) else anchor i
  let X := extend (P := fun o => P.originalOpenPairs (o.map σ)) x xs
  have conv := (K.convergesIff_self y ⟨t,interior_subset ht⟩ xs).mpr
    ⟨fun _ => (y,t),K.eventually_embedding.mono (fun i hi =>
      ⟨hi.1 (interior_subset ht),interior_subset ht,by
        dsimp only [xs]; rw [dite_eq_left (hi.1 (interior_subset ht))]⟩),tendsto_const_nhds⟩
  let k (i : ℕ) (z : ℝ × K.lim.Carrier) :=
    if hi : z.1 ∈ (K.chart i).times then P.sliceKernelDensity z.1 (σ i)
      (((K.chart i).slice ⟨z.1,hi⟩ (K.toCarrier i z.2)).val) else 0
  let d := pullFun K.lim id (nonterminalDensity hI R.conjugate) (t,y)
  have dens := P.original_strict_past_actual_density_converges full hH σ hσ K
  have kd : Tendsto (fun i => k i (t,y)) atTop (𝓝 d) := dens.tendsto_at ht
  obtain ⟨m,hm,low,_⟩ := closedRegularChart_eventual_positive_density R hI K.lim k dens
    {(t,y)} (isCompact_singleton) (by intro z hz; simpa only [mem_singleton_iff.mp hz] using ht)
  have dpos : 0 < d := hm.trans_le (low (t,y) (mem_singleton _))
  have potential : Tendsto (fun i => kernelPotential (P.metric (σ i)) (P.originalKernel (σ i))
      (xs i).time h (P.pole (σ i)) (xs i).point.val) atTop
      (𝓝 (-Real.log d - (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(h-t)))) := by
    apply Tendsto.congr' _ ((kd.log dpos.ne').neg.sub_const _)
    filter_upwards [K.eventually_embedding] with i hi
    have ti := hi.1 (interior_subset ht)
    rw [show xs i = (K.chart i).toSpaceTime (K.toCarrier i y, ⟨t,ti⟩) from dite_eq_left ti]
    dsimp only [k]
    rw [dite_eq_left ti]
    rfl
  exact win σ hσ X conv hband.1 _ cap potential
end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
