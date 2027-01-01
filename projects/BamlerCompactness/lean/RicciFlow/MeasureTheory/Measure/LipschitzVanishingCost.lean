/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Vanishing Lipschitz costs at support points
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure
/-- Uniformly Lipschitz nonnegative costs with vanishing integrals along a
weakly convergent family tend to zero at every point of the limiting support. -/
theorem tendsto_zero_of_lipschitz_lintegral_tendsto_zero
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {f : ι → X → ℝ} {K : NNReal}
    (hf : ∀ i, LipschitzWith K (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    (hcost : Tendsto (fun i => ∫⁻ y, ENNReal.ofReal (f i y) ∂(μs i : Measure X))
      l (𝓝 0)) {x : X} (hx : x ∈ (μ : Measure X).support) :
    Tendsto (fun i => f i x) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans_le (hf0 i x)
  · intro ε hε
    let r : ℝ := ε / (2 * ((K : ℝ) + 1))
    have hr : 0 < r := by dsimp [r]; positivity
    have hrmul : r * (2 * ((K : ℝ) + 1)) = ε := by
      dsimp [r]
      exact div_mul_cancel₀ _ (by positivity)
    have hKr : (K : ℝ) * r < ε / 2 := by nlinarith
    have hball : 0 < (μ : Measure X) (Metric.ball x r) :=
      (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hr)
    obtain ⟨m, hm0, hm⟩ := exists_between hball
    have hmass : ∀ᶠ i in l, m < (μs i : Measure X) (Metric.ball x r) :=
      eventually_lt_of_lt_liminf
        (hm.trans_le (le_liminf_measure_open_of_tendsto hμ Metric.isOpen_ball))
    have hcpos : 0 < ENNReal.ofReal (ε / 2) * m :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne' hm0.ne'
    filter_upwards [hmass, hcost.eventually_lt_const hcpos] with i hi hci
    by_contra h
    have hfx : ε ≤ f i x := le_of_not_gt h
    have hsub : Metric.ball x r ⊆ {y | ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal (f i y)} := by
      intro y hy
      have hxy : dist x y < r := by simpa only [Metric.mem_ball, dist_comm] using hy
      have hLip := (hf i).dist_le_mul x y
      rw [Real.dist_eq] at hLip
      have hmul : (K : ℝ) * dist x y ≤ (K : ℝ) * r :=
        mul_le_mul_of_nonneg_left hxy.le K.coe_nonneg
      apply ENNReal.ofReal_le_ofReal
      have habs := le_abs_self (f i x - f i y)
      linarith
    have hb : ENNReal.ofReal (ε / 2) * m ≤
        ∫⁻ y, ENNReal.ofReal (f i y) ∂(μs i : Measure X) :=
      (mul_le_mul' le_rfl (hi.le.trans (measure_mono hsub))).trans
        (mul_meas_ge_le_lintegral ((hf i).continuous.measurable.ennreal_ofReal) _)
    exact (not_le_of_gt hci) hb
end MeasureTheory.ProbabilityMeasure
