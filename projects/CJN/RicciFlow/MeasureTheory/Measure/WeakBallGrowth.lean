/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import RicciFlow.MeasureTheory.Measure.BallGrowthHausdorff

/-! Ball-growth and atomic-mass bounds under weak convergence of finite
measures in a common ambient metric space. Moving centers and converging
lower cutoff radii are explicit. Applications to varying geometric spaces
must still construct the embeddings, weak convergence and radius witnesses. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory.FiniteMeasure
variable {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {L : Filter ι} [NeBot L] {μ : FiniteMeasure X} {μs : ι → FiniteMeasure X}

/-- Eventual open-set bounds pass to weak limits of finite measures with varying total masses. -/
theorem measure_open_le_of_eventually_le (hμ : Tendsto μs L (𝓝 μ))
    {U : Set X} (hU : IsOpen U) {C : ℝ≥0∞}
    (hbound : ∀ᶠ i in L, (μs i : Measure X) U ≤ C) :
    (μ : Measure X) U ≤ C := by
  have hmass : Tendsto (fun i => (μs i : Measure X) univ) L
      (𝓝 ((μ : Measure X) univ)) := by
    simpa only [Function.comp_def, ennreal_mass] using
      (ENNReal.continuous_coe.tendsto μ.mass).comp hμ.mass
  have hcomp := limsup_measure_closed_le_of_tendsto hμ hU.isClosed_compl
  have hevent : ∀ᶠ i in L,
      (μs i : Measure X) univ - C ≤ (μs i : Measure X) Uᶜ := by
    filter_upwards [hbound] with i hi
    apply tsub_le_iff_right.mpr
    rw [← measure_add_measure_compl hU.measurableSet]
    simpa only [add_comm] using add_le_add_right hi ((μs i : Measure X) Uᶜ)
  have hsub : (μ : Measure X) univ - C ≤ (μ : Measure X) Uᶜ := by
    have h := (limsup_le_limsup hevent).trans hcomp
    rwa [ENNReal.limsup_sub_const, hmass.limsup_eq] at h
  have hadd := tsub_le_iff_right.mp hsub
  rw [← measure_add_measure_compl hU.measurableSet] at hadd
  exact (ENNReal.add_le_add_iff_left (measure_ne_top (μ : Measure X) Uᶜ)).mp
    (by simpa only [add_comm] using hadd)

/-- Moving-center ball growth passes to every positive limiting radius at or above the
limiting cutoff and strictly inside the upper observation radius. -/
theorem ball_bound_of_tendsto_centers
    (hμ : Tendsto μs L (𝓝 μ)) {xs : ι → X} {x : X} (hx : Tendsto xs L (𝓝 x))
    (k : ℕ) (C : ℝ≥0) {a R r : ℝ} (hr : 0 < r) (har : a ≤ r) (hrR : r < R)
    (hbound : ∀ s : ℝ, 0 < s → a < s → s ≤ R →
      ∀ᶠ i in L, (μs i : Measure X) (Metric.ball (xs i) s) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal s ^ k) :
    (μ : Measure X) (Metric.ball x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
  have hlim : Tendsto (fun s : ℝ => (C : ℝ≥0∞) * ENNReal.ofReal s ^ k)
      (𝓝[>] r) (𝓝 ((C : ℝ≥0∞) * ENNReal.ofReal r ^ k)) :=
    ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      ((ENNReal.continuous_pow k).comp ENNReal.continuous_ofReal)).continuousAt.tendsto.mono_left
        inf_le_left
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hrR).filter_mono inf_le_left] with s hrs hsR
  apply measure_open_le_of_eventually_le hμ Metric.isOpen_ball
  have hdist : ∀ᶠ i in L, dist (xs i) x < s - r :=
    hx.eventually (Metric.ball_mem_nhds x (sub_pos.mpr hrs))
  filter_upwards [hdist, hbound s (hr.trans hrs) (har.trans_lt hrs) hsR.le] with i hi hib
  apply le_trans (measure_mono ?_) hib
  intro y hy
  have hyx : dist y x < r := hy
  have htri := dist_triangle y x (xs i)
  have hix : dist x (xs i) < s - r := by simpa only [dist_comm] using hi
  change dist y (xs i) < s
  linarith

/-- Admissible-scale growth passes to the weak limit when the centers and lower radius
cutoffs converge. No bound below the limiting cutoff is asserted. -/
theorem ball_bound_of_tendsto_centers_and_radii
    (hμ : Tendsto μs L (𝓝 μ)) {xs : ι → X} {x : X} (hx : Tendsto xs L (𝓝 x))
    {rs : ι → ℝ} {a : ℝ} (ha : Tendsto rs L (𝓝 a))
    (k : ℕ) (C : ℝ≥0) {R r : ℝ} (hr : 0 < r) (har : a ≤ r) (hrR : r < R)
    (hbound : ∀ i, ∀ s : ℝ, 0 < s → rs i ≤ s → s ≤ R →
      (μs i : Measure X) (Metric.ball (xs i) s) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal s ^ k) :
    (μ : Measure X) (Metric.ball x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
  apply ball_bound_of_tendsto_centers hμ hx k C hr har hrR
  intro s hs has hsR
  filter_upwards [ha.eventually (eventually_lt_nhds has)] with i hi
  exact hbound i s hs hi.le hsR

/-- At centers whose approximating cutoff radii tend to zero, the weak limit is dominated by
Hausdorff measure. This comparison does not assume rectifiability or a Minkowski-content
bound. -/
theorem restrict_le_hausdorffMeasure_of_tendsto_ball_bounds
    (hμ : Tendsto μs L (𝓝 μ)) (k : ℕ) {S : Set X} (hS : MeasurableSet S)
    (C : ℝ≥0) (hC : 0 < C) {R : ℝ} (hR : 0 < R)
    (happrox : ∀ x ∈ S, ∃ (xs : ι → X) (rs : ι → ℝ),
      Tendsto xs L (𝓝 x) ∧ Tendsto rs L (𝓝 0) ∧
      ∀ i, ∀ s : ℝ, 0 < s → rs i ≤ s → s ≤ R →
        (μs i : Measure X) (Metric.ball (xs i) s) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal s ^ k) :
    (μ : Measure X).restrict S ≤ (C : ℝ≥0∞) • (μH[(k : ℝ)]).restrict S := by
  apply MeasureTheory.restrict_le_hausdorffMeasure_of_ball_bound
    (μ : Measure X) k hS C hC (half_pos hR)
  intro x hx r hr hrR
  obtain ⟨xs, rs, hxs, hrs, hb⟩ := happrox x hx
  exact ball_bound_of_tendsto_centers_and_radii hμ hxs hrs k C hr hr.le
    (hrR.trans_lt (half_lt_self hR)) hb

/-- A converging sequence of atom locations and lower masses retains at least that mass in
the weak limit. Additional mass may accumulate at the same point. -/
theorem le_singleton_of_tendsto_atoms
    (hμ : Tendsto μs L (𝓝 μ)) {xs : ι → X} {x : X} (hx : Tendsto xs L (𝓝 x))
    {ws : ι → ℝ≥0∞} {w : ℝ≥0∞} (hw : Tendsto ws L (𝓝 w))
    (hbound : ∀ᶠ i in L, ws i ≤ (μs i : Measure X) {xs i}) :
    w ≤ (μ : Measure X) {x} := by
  have hballs : ∀ r : ℝ, 0 < r → w ≤ (μ : Measure X) (Metric.closedBall x r) := by
    intro r hr
    have hevent : ∀ᶠ i in L, ws i ≤ (μs i : Measure X) (Metric.closedBall x r) := by
      filter_upwards [hbound, hx.eventually (Metric.ball_mem_nhds x hr)] with i hi hxi
      exact hi.trans (measure_mono (singleton_subset_iff.mpr hxi.le))
    have h := (limsup_le_limsup hevent).trans
      (limsup_measure_closed_le_of_tendsto hμ Metric.isClosed_closedBall)
    rwa [hw.limsup_eq] at h
  have hlim := tendsto_measure_biInter_gt (μ := (μ : Measure X)) (a := (0 : ℝ))
    (s := fun r => Metric.closedBall x r)
    (fun _ _ => Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
    (fun _ _ _ hrs => Metric.closedBall_subset_closedBall hrs)
    ⟨1, zero_lt_one, measure_ne_top _ _⟩
  simp only [Metric.biInter_gt_closedBall, Metric.closedBall_zero] at hlim
  exact ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hballs r hr)

/-- Positive limiting radii give two-sided comparison of the limiting atom with the radius
power. The upper estimate uses only an admissible positive radius. -/
theorem singleton_mass_comparable_of_tendsto_radii
    (hμ : Tendsto μs L (𝓝 μ)) {xs : ι → X} {x : X} (hx : Tendsto xs L (𝓝 x))
    {rs : ι → ℝ} {a : ℝ} (ha : Tendsto rs L (𝓝 a))
    (k : ℕ) (C : ℝ≥0) {R : ℝ} (ha0 : 0 < a) (haR : a < R)
    (hlower : ∀ᶠ i in L, ENNReal.ofReal (rs i) ^ k ≤ (μs i : Measure X) {xs i})
    (hupper : ∀ i, ∀ s : ℝ, 0 < s → rs i ≤ s → s ≤ R →
      (μs i : Measure X) (Metric.ball (xs i) s) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal s ^ k) :
    ENNReal.ofReal a ^ k ≤ (μ : Measure X) {x} ∧
      (μ : Measure X) {x} ≤ (C : ℝ≥0∞) * ENNReal.ofReal a ^ k := by
  constructor
  · apply le_singleton_of_tendsto_atoms hμ hx
      (((ENNReal.continuous_pow k).comp ENNReal.continuous_ofReal).tendsto a |>.comp ha)
    exact hlower
  · apply le_trans (measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self ha0)))
    exact ball_bound_of_tendsto_centers_and_radii hμ hx ha k C ha0 le_rfl haR hupper

end MeasureTheory.FiniteMeasure
