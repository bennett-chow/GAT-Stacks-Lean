/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.WeakConditioning
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Mass convergence for moving balls

Weak convergence, convergence of centers and radii, and a null limiting sphere
imply convergence of both open- and closed-ball masses. The approximating
measures may charge their spheres. No positivity of the limiting radius or
measure is required.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory

private theorem probability_tendsto_moving_balls
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {ps : ι → X} {p : X}
    (hp : Tendsto ps l (𝓝 p)) {rs : ι → ℝ} {r : ℝ}
    (hr : Tendsto rs l (𝓝 r)) (hsphere : (μ : Measure X) (sphere p r) = 0) :
    Tendsto (fun i => μs i (ball (ps i) (rs i))) l (𝓝 (μ (ball p r))) ∧
    Tendsto (fun i => μs i (closedBall (ps i) (rs i))) l
      (𝓝 (μ (closedBall p r))) := by
  have hupper : l.limsup (fun i => (μs i : Measure X) (closedBall (ps i) (rs i))) ≤
      (μ : Measure X) (closedBall p r) := by
    have ht := tendsto_measure_biInter_gt (μ := (μ : Measure X))
      (s := fun a : ℝ => closedBall p a) (a := r)
      (fun _ _ => isClosed_closedBall.nullMeasurableSet)
      (fun _ _ _ hab => closedBall_subset_closedBall hab)
      ⟨r + 1, by linarith, measure_ne_top _ _⟩
    rw [biInter_gt_closedBall] at ht
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hnear : ∀ᶠ i in l, dist (ps i) p + rs i < a := by
      have hh := (tendsto_iff_dist_tendsto_zero.mp hp).add hr
      rw [zero_add] at hh
      exact hh.eventually (Iio_mem_nhds ha)
    calc
      _ ≤ l.limsup (fun i => (μs i : Measure X) (closedBall p a)) := by
        refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [hnear] with i hi
        apply measure_mono
        intro y hy
        exact (dist_triangle y (ps i) p).trans
          (by have hh : dist y (ps i) ≤ rs i := hy; linarith)
      _ ≤ _ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ
        isClosed_closedBall
  have hlower : (μ : Measure X) (ball p r) ≤
      l.liminf (fun i => (μs i : Measure X) (ball (ps i) (rs i))) := by
    have hmono : Monotone (fun a : Iio r => ball p (a : ℝ)) :=
      fun _ _ hab => ball_subset_ball hab
    have heq : (⋃ a : Iio r, ball p (a : ℝ)) = ball p r := by
      simpa only [iUnion_subtype, mem_Iio] using biUnion_lt_ball p r
    rw [← heq, hmono.measure_iUnion]
    apply iSup_le
    intro a
    have hnear : ∀ᶠ i in l, (a : ℝ) + dist (ps i) p < rs i := by
      have hh := hr.sub (tendsto_iff_dist_tendsto_zero.mp hp)
      rw [sub_zero] at hh
      filter_upwards [hh.eventually (Ioi_mem_nhds a.2)] with i hi
      linarith
    calc
      _ ≤ l.liminf (fun i => (μs i : Measure X) (ball p (a : ℝ))) :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_ball
      _ ≤ _ := by
        refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [hnear] with i hi
        apply measure_mono
        intro y hy
        have hh : dist y p < (a : ℝ) := hy
        have htri := dist_triangle y p (ps i)
        rw [dist_comm p (ps i)] at htri
        change dist y (ps i) < rs i
        linarith
  have heq : (μ : Measure X) (closedBall p r) = (μ : Measure X) (ball p r) := by
    rw [← closedBall_sdiff_sphere, measure_sdiff_null hsphere]
  have hopen := tendsto_of_le_liminf_of_limsup_le hlower
    ((limsup_le_limsup (Eventually.of_forall fun i =>
      measure_mono (ball_subset_closedBall (x := ps i) (ε := rs i)))).trans
      (hupper.trans_eq heq))
  have hclosed := tendsto_of_le_liminf_of_limsup_le
    (heq.le.trans (hlower.trans (liminf_le_liminf (Eventually.of_forall fun i =>
      measure_mono (ball_subset_closedBall (x := ps i) (ε := rs i)))))) hupper
  simp only [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hopen hclosed
  exact ⟨ENNReal.tendsto_coe.mp hopen, ENNReal.tendsto_coe.mp hclosed⟩

private theorem finite_tendsto_moving_balls
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {ps : ι → X} {p : X}
    (hp : Tendsto ps l (𝓝 p)) {rs : ι → ℝ} {r : ℝ}
    (hr : Tendsto rs l (𝓝 r)) (hsphere : (μ : Measure X) (sphere p r) = 0) :
    Tendsto (fun i => μs i (ball (ps i) (rs i))) l (𝓝 (μ (ball p r))) ∧
    Tendsto (fun i => μs i (closedBall (ps i) (rs i))) l
      (𝓝 (μ (closedBall p r))) := by
  let : Nonempty X := ⟨p⟩
  by_cases hzero : μ = 0
  · subst μ
    have hmass := hμ.mass
    constructor
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmass
        (fun i => zero_le) (fun i => (μs i).apply_le_mass _)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmass
        (fun i => zero_le) (fun i => (μs i).apply_le_mass _)
  · have hs : μ.normalize (sphere p r) = 0 := by
      rw [μ.normalize_eq_of_nonzero hzero]
      have hh : μ (sphere p r) = 0 := by
        apply ENNReal.coe_eq_zero.mp
        simpa only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hsphere
      rw [hh, mul_zero]
    have hs' : (μ.normalize : Measure X) (sphere p r) = 0 := by
      simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_zero]
        using congrArg (fun a : ℝ≥0 => (a : ℝ≥0∞)) hs
    obtain ⟨ho, hc⟩ := probability_tendsto_moving_balls
      (FiniteMeasure.tendsto_normalize_of_tendsto hμ hzero) hp hr hs'
    constructor
    · simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hμ.mass.mul ho
    · simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hμ.mass.mul hc

/-- Open-ball masses converge under weak convergence with moving centers and
radii whenever the limiting sphere is null. -/
theorem FiniteMeasure.tendsto_ball_of_sphere_null
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {ps : ι → X} {p : X}
    (hp : Tendsto ps l (𝓝 p)) {rs : ι → ℝ} {r : ℝ}
    (hr : Tendsto rs l (𝓝 r)) (hsphere : (μ : Measure X) (sphere p r) = 0) :
    Tendsto (fun i => μs i (ball (ps i) (rs i))) l (𝓝 (μ (ball p r))) :=
  (finite_tendsto_moving_balls hμ hp hr hsphere).1

/-- Closed-ball masses converge under weak convergence with moving centers and
radii whenever the limiting sphere is null. -/
theorem FiniteMeasure.tendsto_closedBall_of_sphere_null
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {ps : ι → X} {p : X}
    (hp : Tendsto ps l (𝓝 p)) {rs : ι → ℝ} {r : ℝ}
    (hr : Tendsto rs l (𝓝 r)) (hsphere : (μ : Measure X) (sphere p r) = 0) :
    Tendsto (fun i => μs i (closedBall (ps i) (rs i))) l
      (𝓝 (μ (closedBall p r))) :=
  (finite_tendsto_moving_balls hμ hp hr hsphere).2

end MeasureTheory
