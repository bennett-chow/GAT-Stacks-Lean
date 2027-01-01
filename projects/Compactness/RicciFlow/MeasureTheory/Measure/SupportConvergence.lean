/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Filter.ApproximateSelection
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Support
/-! # Support points and moving balls under weak probability convergence
Positive mass near a limit support point persists in moving balls. Actual points
in varying source carriers can be selected to approach any supported mapped limit.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace MeasureTheory.ProbabilityMeasure

/-- Weak convergence and convergence of centers to a supported point give an
eventual positive lower mass bound on every fixed positive-radius moving ball. -/
theorem exists_pos_eventually_le_measure_ball_of_tendsto
    {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {l : Filter ι} {μn : ι → ProbabilityMeasure Z} {μ : ProbabilityMeasure Z}
    (hμ : Tendsto μn l (𝓝 μ)) {x : Z} (hx : x ∈ (μ : Measure Z).support)
    {xn : ι → Z} (hxn : Tendsto xn l (𝓝 x)) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in l, ENNReal.ofReal c ≤
      (μn n : Measure Z) (Metric.ball (xn n) r) := by
  have hpos : 0 < (μ : Measure Z) (Metric.ball x (r / 2)) :=
    (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x (by positivity))
  obtain ⟨c, hc, hcm⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  refine ⟨c, by exact_mod_cast hc, ?_⟩
  have he : ∀ᶠ n in l, (c : ℝ≥0∞) < (μn n : Measure Z) (Metric.ball x (r / 2)) :=
    eventually_lt_of_lt_liminf (hcm.trans_le
      (le_liminf_measure_open_of_tendsto hμ Metric.isOpen_ball))
  have hnear : ∀ᶠ n in l, dist (xn n) x < r / 2 :=
    hxn.eventually (Metric.ball_mem_nhds x (by positivity))
  filter_upwards [he, hnear] with n hn hnx
  have hsub : Metric.ball x (r / 2) ⊆ Metric.ball (xn n) r := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    have hd := dist_triangle y x (xn n)
    rw [dist_comm x (xn n)] at hd
    linarith
  simpa only [ENNReal.ofReal_coe_nnreal] using hn.le.trans (measure_mono hsub)

/-- A supported weak limit of mapped probabilities admits an actual sequence of
source points whose images converge to the prescribed support point. -/
theorem exists_tendsto_points_of_mem_support_map_limit
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μn : ∀ n, ProbabilityMeasure (X n)) (f : ∀ n, X n → Z)
    (hf : ∀ n, Measurable (f n)) {μ : ProbabilityMeasure Z}
    (hμ : Tendsto (fun n => (μn n).map (f n)) atTop (𝓝 μ))
    {x : Z} (hx : x ∈ (μ : Measure Z).support) :
    ∃ xn : ∀ n, X n, Tendsto (fun n => f n (xn n)) atTop (𝓝 x) := by
  have hsmall : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      ∃ y : X n, edist (f n y) x < ENNReal.ofReal r := by
    intro r hr
    obtain ⟨c, hc, hmass⟩ := exists_pos_eventually_le_measure_ball_of_tendsto hμ hx
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)) hr
    filter_upwards [hmass] with n hn
    have hpos : 0 < (((μn n).map (f n) : ProbabilityMeasure Z) : Measure Z)
        (Metric.ball x r) := (ENNReal.ofReal_pos.mpr hc).trans_le hn
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (hf n) Metric.isOpen_ball.measurableSet] at hpos
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hpos.ne'
    refine ⟨y, ?_⟩
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr hy
  obtain ⟨xn, hxn⟩ := ENNReal.exists_tendsto_zero_of_eventually_exists
    (fun n y => edist (f n y) x) (fun n => by
      obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure (μn n : Measure (X n))
      exact ⟨y, edist_ne_top _ _⟩) hsmall
  exact ⟨xn, tendsto_iff_edist_tendsto_0.mpr hxn⟩
end MeasureTheory.ProbabilityMeasure
