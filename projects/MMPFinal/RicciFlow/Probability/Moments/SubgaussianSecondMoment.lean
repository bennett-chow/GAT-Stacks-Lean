/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Moments.SubGaussian

/-!
# Explicit second moments from sub-Gaussian control

The two exponential moments at parameters one and minus one bound the
second moment. This bound is deliberately nonsharp: it supplies a uniform
moment for convergence of unbounded tests. Centering produces the original
test's actual L2 domain and its second-moment bound via the variance identity.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace ProbabilityTheory.HasSubgaussianMGF
/-- A sub-Gaussian moment-generating bound gives a uniform finite second-moment bound. -/
theorem integral_sq_le_four_mul_exp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) :
    (∫ x, X x ^ 2 ∂μ) ≤ 4 * Real.exp ((c : ℝ) / 2) := by
  have hp : Integrable (fun x => Real.exp (X x)) μ := by
    simpa only [one_mul] using h.integrable_exp_mul 1
  have hn : Integrable (fun x => Real.exp (-X x)) μ := by
    simpa only [neg_one_mul] using h.integrable_exp_mul (-1)
  have hs : Integrable (fun x => X x ^ 2) μ := (h.memLp 2).integrable_sq
  have hb (x : Ω) : X x ^ 2 ≤ 2 * (Real.exp (X x) + Real.exp (-X x)) := by
    have ht := Real.pow_div_factorial_le_exp |X x| (abs_nonneg _) 2
    norm_num only [Nat.factorial, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      mul_one, sq_abs] at ht
    by_cases hx : 0 ≤ X x
    · rw [abs_of_nonneg hx] at ht
      nlinarith [Real.exp_pos (-X x)]
    · rw [abs_of_neg (lt_of_not_ge hx)] at ht
      nlinarith [Real.exp_pos (X x)]
  have hi := integral_mono hs ((hp.add hn).const_mul 2) hb
  have hmgfp : (∫ x, Real.exp (X x) ∂μ) ≤ Real.exp ((c : ℝ) / 2) := by
    simpa only [mgf, one_mul, one_pow, mul_one] using h.mgf_le 1
  have hmgfn : (∫ x, Real.exp (-X x) ∂μ) ≤ Real.exp ((c : ℝ) / 2) := by
    simpa only [mgf, neg_one_mul, neg_one_sq, mul_one] using h.mgf_le (-1)
  rw [integral_const_mul] at hi
  simp only [Pi.add_apply] at hi
  rw [integral_add hp hn] at hi
  linarith
end ProbabilityTheory.HasSubgaussianMGF

namespace ProbabilityTheory.HasSubgaussianMGF
/-- Centered sub-Gaussian control produces the original test's L2 domain and second-moment bound. -/
theorem memLp_and_integral_sq_le_of_centered
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂μ) c μ) :
    MemLp f 2 μ ∧ (∫ x, f x ^ 2 ∂μ) ≤
      (∫ x, f x ∂μ) ^ 2 + 4 * Real.exp ((c : ℝ) / 2) := by
  have hc : MemLp (fun x => f x - ∫ y, f y ∂μ) 2 μ := by
    simpa using h.memLp 2
  have hf : MemLp f 2 μ := by
    convert hc.add (memLp_const (∫ y, f y ∂μ)) using 1
    funext x
    simp only [Pi.add_apply, sub_add_cancel]
  have hb := h.integral_sq_le_four_mul_exp
  rw [← variance_eq_integral hf.aestronglyMeasurable.aemeasurable, variance_eq_sub hf] at hb
  simp only [Pi.pow_apply] at hb
  exact ⟨hf, by linarith⟩
end ProbabilityTheory.HasSubgaussianMGF
