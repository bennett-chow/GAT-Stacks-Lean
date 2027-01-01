/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.LipschitzVanishingCost
/-! # Vanishing extended costs at support points
An additive spatial modulus and vanishing integrals force pointwise vanishing
on the limiting support, even when the costs may be infinite.
-/
open MeasureTheory ProbabilityMeasure Set Filter
open scoped ENNReal NNReal Topology
namespace MeasureTheory.ProbabilityMeasure

/-- Extended nonnegative costs with a uniform additive edistance bound and vanishing
integrals tend to zero at every point in the limiting probability support. -/
theorem tendsto_zero_of_edist_bound_lintegral_tendsto_zero
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {f : ι → X → ℝ≥0∞} {K : ℝ≥0}
    (hf : ∀ i x y, f i x ≤ f i y + (K : ℝ≥0∞) * edist x y)
    (hm : ∀ i, Measurable (f i))
    (hcost : Tendsto (fun i => ∫⁻ y, f i y ∂(μs i : Measure X)) l (𝓝 0))
    {x : X} (hx : x ∈ (μ : Measure X).support) :
    Tendsto (fun i => f i x) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨a, ha, haε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  let r : ℝ := a / (2 * ((K : ℝ) + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrmul : r * (2 * ((K : ℝ) + 1)) = a := by
    dsimp [r]
    exact div_mul_cancel₀ _ (by positivity)
  have hKr : (K : ℝ) * r < a / 2 := by nlinarith
  have hball : 0 < (μ : Measure X) (Metric.ball x r) :=
    (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hr)
  obtain ⟨m, hm0, hmμ⟩ := exists_between hball
  have hmass : ∀ᶠ i in l, m < (μs i : Measure X) (Metric.ball x r) :=
    eventually_lt_of_lt_liminf
      (hmμ.trans_le (le_liminf_measure_open_of_tendsto hμ Metric.isOpen_ball))
  have hcpos : 0 < ENNReal.ofReal (a / 2) * m :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hm0.ne'
  filter_upwards [hmass, hcost.eventually_lt_const hcpos] with i hi hci
  by_contra h
  have hfx : (a : ℝ≥0∞) < f i x := haε.trans_le (le_of_not_ge h)
  have hsub : Metric.ball x r ⊆ {y | ENNReal.ofReal (a / 2) ≤ f i y} := by
    intro y hy
    have hxy : dist x y < r := by simpa only [Metric.mem_ball, dist_comm] using hy
    have hmul : (K : ℝ) * dist x y ≤ a / 2 :=
      (mul_le_mul_of_nonneg_left hxy.le K.coe_nonneg).trans hKr.le
    have hmul' : (K : ℝ≥0∞) * edist x y ≤ ENNReal.ofReal (a / 2) := by
      simpa only [edist_dist, ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        using ENNReal.ofReal_le_ofReal hmul
    by_contra hfy
    have hle : f i x ≤ ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) :=
      (hf i x y).trans (add_le_add (le_of_not_ge hfy) hmul')
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
      ENNReal.ofReal_coe_nnreal] at hle
    exact (not_le_of_gt hfx) hle
  have hb : ENNReal.ofReal (a / 2) * m ≤ ∫⁻ y, f i y ∂(μs i : Measure X) :=
    (mul_le_mul' le_rfl (hi.le.trans (measure_mono hsub))).trans
      (mul_meas_ge_le_lintegral (hm i) _)
  exact (not_le_of_gt hci) hb
end MeasureTheory.ProbabilityMeasure
