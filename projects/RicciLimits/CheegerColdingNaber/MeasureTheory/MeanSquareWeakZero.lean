/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Variance

/-! Weak testing identifies a zero limit from genuine mean-square compactness. -/
noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology
namespace MeasureTheory

/-- Mean-square approximants and vanishing pairings against those same tests
force both the original squared and absolute integrals to tend to zero. -/
theorem tendsto_integral_sq_and_abs_zero_of_mean_square_approximation
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, ProbabilityMeasure (X i))
    (f : ∀ i, X i → ℝ) (A : ∀ i, ℕ → X i → ℝ)
    (hf : ∀ i, MemLp (f i) 2 (μ i : Measure (X i)))
    (hA : ∀ i m, MemLp (A i m) 2 (μ i : Measure (X i)))
    (herr : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ᶠ i in atTop,
      (∫⁻ x, ‖f i x - A i m x‖ₑ ^ 2 ∂(μ i : Measure (X i))) ≤ ENNReal.ofReal ε)
    (hweak : ∀ m, Tendsto (fun i => ∫ x, f i x * A i m x ∂(μ i : Measure (X i)))
      atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, (f i x) ^ 2 ∂(μ i : Measure (X i))) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ x, |f i x| ∂(μ i : Measure (X i))) atTop (𝓝 0) := by
  have hsq : Tendsto (fun i => ∫ x, (f i x) ^ 2 ∂(μ i : Measure (X i))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨m, hm⟩ := herr (ε / 2) (by positivity)
    filter_upwards [hm, Metric.tendsto_nhds.mp (hweak m) (ε / 4) (by positivity)] with i hi hwi
    have heint : Integrable (fun x => (f i x - A i m x) ^ 2) (μ i : Measure (X i)) := by
      simpa only [Pi.sub_apply] using! ((hf i).sub (hA i m)).integrable_sq
    have hprod : Integrable (fun x => f i x * A i m x) (μ i : Measure (X i)) := by
      simpa only [Pi.mul_apply] using! (hf i).integrable_mul (hA i m)
    have he : (∫ x, (f i x - A i m x) ^ 2 ∂(μ i : Measure (X i))) ≤ ε / 2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ofReal_integral_eq_lintegral_ofReal heint
        (Eventually.of_forall fun x => sq_nonneg _)]
      convert hi using 1
      congr 1
      funext x
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    have hb : (∫ x, (f i x) ^ 2 ∂(μ i : Measure (X i))) ≤
        (∫ x, (f i x - A i m x) ^ 2 ∂(μ i : Measure (X i))) +
          2 * ∫ x, f i x * A i m x ∂(μ i : Measure (X i)) := by
      rw [← integral_const_mul, ← integral_add heint (hprod.const_mul 2)]
      apply integral_mono (hf i).integrable_sq
        (heint.add (hprod.const_mul 2))
      intro x
      change (f i x) ^ 2 ≤ (f i x - A i m x) ^ 2 + 2 * (f i x * A i m x)
      nlinarith [sq_nonneg (A i m x)]
    have hn : 0 ≤ ∫ x, (f i x) ^ 2 ∂(μ i : Measure (X i)) :=
      integral_nonneg fun x => sq_nonneg _
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg hn]
    simp only [Real.dist_eq, sub_zero] at hwi
    have hw := (le_abs_self (∫ x, f i x * A i m x ∂(μ i : Measure (X i)))).trans_lt hwi
    linarith
  refine ⟨hsq, ?_⟩
  have hb (i : ℕ) : (∫ x, |f i x| ∂(μ i : Measure (X i))) ≤
      Real.sqrt (∫ x, (f i x) ^ 2 ∂(μ i : Measure (X i))) := by
    have hmem : MemLp (fun x => |f i x|) 2 (μ i : Measure (X i)) := by
      simpa only [Real.norm_eq_abs] using (hf i).norm
    have hv := ProbabilityTheory.variance_nonneg (fun x => |f i x|) (μ i : Measure (X i))
    rw [ProbabilityTheory.variance_eq_sub hmem] at hv
    simp only [Pi.pow_apply, sq_abs] at hv
    have hn : 0 ≤ ∫ x, (f i x) ^ 2 ∂(μ i : Measure (X i)) :=
      integral_nonneg fun x => sq_nonneg _
    have ha : 0 ≤ ∫ x, |f i x| ∂(μ i : Measure (X i)) :=
      integral_nonneg fun x => abs_nonneg _
    nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg (∫ x, (f i x) ^ 2 ∂(μ i : Measure (X i)))]
  apply squeeze_zero (fun i => integral_nonneg fun x => abs_nonneg _) hb
  simpa only [Real.sqrt_zero] using hsq.sqrt

end MeasureTheory
