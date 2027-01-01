/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Algebra.QuadraticDiscriminant
import RicciFlow.MeasureTheory.Information.TiltedRelativeEntropy
import RicciFlow.MeasureTheory.Information.DominatedRelativeEntropy

/-!
# Entropy and sub-Gaussian test expectations

The canonical sub-Gaussian MGF structure supplies all exponential
integrability domains. Entropy duality yields a nonnegative quadratic,
whose discriminant gives the test expectation estimate, including zero
variance parameter. Under probability domination, both finite entropy
and the test's first-moment domain are produced. Centering then gives
the actual change of expectation needed for endpoint cost functions.
-/

noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal NNReal Topology
namespace ProbabilityTheory.HasSubgaussianMGF
/-- A sub-Gaussian test has a quantitative expectation bound under finite relative entropy. -/
theorem abs_integral_le_sqrt_two_mul_klDiv
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c ν)
    (hkl : klDiv μ ν ≠ ∞) (hμ : Integrable X μ) :
    |∫ x, X x ∂μ| ≤ Real.sqrt (2 * (c : ℝ) * (klDiv μ ν).toReal) := by
  have hquad (t : ℝ) : 0 ≤ ((c : ℝ) / 2) * (t * t) +
      (-(∫ x, X x ∂μ)) * t + (klDiv μ ν).toReal := by
    have hd := integral_le_klDiv_add_log_integral_exp hkl (hμ.const_mul t)
      (hX.integrable_exp_mul t)
    rw [integral_const_mul] at hd
    have hc := hX.cgf_le t
    change Real.log (∫ x, Real.exp (t * X x) ∂ν) ≤ (c : ℝ) * t ^ 2 / 2 at hc
    nlinarith
  have hdisc := discrim_le_zero hquad
  simp only [discrim] at hdisc
  have hnonneg : 0 ≤ 2 * (c : ℝ) * (klDiv μ ν).toReal := by positivity
  nlinarith [Real.sq_sqrt hnonneg,
    Real.sqrt_nonneg (2 * (c : ℝ) * (klDiv μ ν).toReal),
    sq_abs (∫ x, X x ∂μ), abs_nonneg (∫ x, X x ∂μ)]
end ProbabilityTheory.HasSubgaussianMGF

namespace ProbabilityTheory.HasSubgaussianMGF
/-- Domination produces the test domain and a logarithmic sub-Gaussian expectation bound. -/
theorem abs_integral_le_sqrt_log_of_le_smul
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {c C : ℝ≥0} (hX : HasSubgaussianMGF X c ν)
    (hdom : μ ≤ (C : ℝ≥0∞) • ν) :
    |∫ x, X x ∂μ| ≤ Real.sqrt (2 * (c : ℝ) * Real.log C) := by
  have hK := klDiv_ne_top_and_toReal_le_log_of_le_smul hdom
  have hμ : Integrable X μ := (hX.integrable.smul_measure (by simp)).mono_measure hdom
  exact (hX.abs_integral_le_sqrt_two_mul_klDiv hK.1 hμ).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hK.2
      (mul_nonneg (by norm_num) c.coe_nonneg)))
end ProbabilityTheory.HasSubgaussianMGF

namespace ProbabilityTheory.HasSubgaussianMGF
/-- A centered sub-Gaussian bound controls the change of expectation under domination. -/
theorem abs_integral_sub_le_sqrt_log_of_le_smul
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℝ} {c C : ℝ≥0}
    (hX : HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂ν) c ν)
    (hdom : μ ≤ (C : ℝ≥0∞) • ν) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ Real.sqrt (2 * (c : ℝ) * Real.log C) := by
  have hiν : Integrable f ν := by
    convert hX.integrable.add (integrable_const (∫ y, f y ∂ν)) using 1
    funext x
    simp only [Pi.add_apply, sub_add_cancel]
  have hiμ : Integrable f μ := (hiν.smul_measure (by simp)).mono_measure hdom
  have hb := hX.abs_integral_le_sqrt_log_of_le_smul hdom
  simpa only [integral_sub hiμ (integrable_const _), integral_const,
    probReal_univ, smul_eq_mul, one_mul] using hb
end ProbabilityTheory.HasSubgaussianMGF

