/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Differential entropy of mixtures at a fixed reference measure

The entropy is the actual integral of `Real.negMulLog` of a density.
Finite absolute entropy and normalization are explicit; the reference measure
need not be finite. The binary mixture bounds include zero densities and the
endpoint weights. Integrability of the mixture entropy is proved from the
pointwise concavity and subadditivity bounds, rather than assumed.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `negMulLog_add_le` from `negMulLog_add_le` in
`Analysis/Integration/EntropyMix.lean`. Changes: the same statement and argument; the proof text is
rewritten.
-/

set_option autoImplicit false

namespace Real
/-- The entropy integrand is subadditive on nonnegative inputs. -/
theorem negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog (a + b) ≤ negMulLog a + negMulLog b := by
  rcases ha.eq_or_lt with h | ha
  · simp [← h]
  rcases hb.eq_or_lt with h | hb
  · simp [← h]
  have h₁ := mul_le_mul_of_nonneg_left
    (log_le_log ha (le_add_of_nonneg_right hb.le)) ha.le
  have h₂ := mul_le_mul_of_nonneg_left
    (log_le_log hb (le_add_of_nonneg_left ha.le)) hb.le
  simp only [negMulLog, neg_mul]
  nlinarith

/-- Pointwise lower and upper bounds for the entropy integrand of a convex mixture. -/
theorem negMulLog_mix_bounds {c a b : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    c * negMulLog a + (1 - c) * negMulLog b ≤ negMulLog (c * a + (1 - c) * b) ∧
    negMulLog (c * a + (1 - c) * b) ≤ c * negMulLog a + (1 - c) * negMulLog b +
      negMulLog c * a + negMulLog (1 - c) * b := by
  constructor
  · simpa only [smul_eq_mul] using concaveOn_negMulLog.2 ha hb hc
      (sub_nonneg.mpr hc1) (by ring : c + (1 - c) = 1)
  · have h := negMulLog_add_le (mul_nonneg hc ha) (mul_nonneg (sub_nonneg.mpr hc1) hb)
    rw [negMulLog_mul, negMulLog_mul] at h
    nlinarith
end Real

namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}

/-- Rescaling a density preserves finite absolute entropy when the density is integrable. -/
theorem integrable_negMulLog_const_mul (c : ℝ) (hf : Integrable f μ)
    (hHf : Integrable (fun x => Real.negMulLog (f x)) μ) :
    Integrable (fun x => Real.negMulLog (c * f x)) μ := by
  simpa only [Real.negMulLog_mul, Pi.add_apply] using!
    (hf.mul_const (Real.negMulLog c)).add (hHf.const_mul c)

/-- Exact entropy rescaling, including the mass of the unnormalized density. -/
theorem integral_negMulLog_const_mul (c : ℝ) (hf : Integrable f μ)
    (hHf : Integrable (fun x => Real.negMulLog (f x)) μ) :
    (∫ x, Real.negMulLog (c * f x) ∂μ) =
      (∫ x, f x ∂μ) * Real.negMulLog c + c * ∫ x, Real.negMulLog (f x) ∂μ := by
  simp_rw [Real.negMulLog_mul]
  rw [integral_add (hf.mul_const _) (hHf.const_mul _), integral_mul_const,
    integral_const_mul]

/-- A convex mixture of integrable densities with finite absolute entropy has finite entropy. -/
theorem integrable_negMulLog_mix {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hHf : Integrable (fun x => Real.negMulLog (f x)) μ)
    (hHg : Integrable (fun x => Real.negMulLog (g x)) μ) :
    Integrable (fun x => Real.negMulLog (c * f x + (1 - c) * g x)) μ := by
  apply integrable_of_le_of_le
    (Real.continuous_negMulLog.comp_aestronglyMeasurable
      ((hf.aestronglyMeasurable.const_mul c).add
        (hg.aestronglyMeasurable.const_mul (1 - c))))
    (g₁ := fun x => c * Real.negMulLog (f x) + (1 - c) * Real.negMulLog (g x))
    (g₂ := fun x => c * Real.negMulLog (f x) + (1 - c) * Real.negMulLog (g x) +
      Real.negMulLog c * f x + Real.negMulLog (1 - c) * g x)
  · filter_upwards [hf0, hg0] with x hfx hgx
    exact (Real.negMulLog_mix_bounds hc hc1 hfx hgx).1
  · filter_upwards [hf0, hg0] with x hfx hgx
    exact (Real.negMulLog_mix_bounds hc hc1 hfx hgx).2
  · exact (hHf.const_mul c).add (hHg.const_mul (1 - c))
  · exact (((hHf.const_mul c).add (hHg.const_mul (1 - c))).add
      (hf.const_mul (Real.negMulLog c))).add (hg.const_mul (Real.negMulLog (1 - c)))

/-- Differential entropy is concave, and its gain under a binary probability mixture
is at most the binary entropy of the mixing weight. Both assertions use one
fixed reference measure, with zero densities and endpoint weights allowed. -/
theorem integral_negMulLog_mix_bounds {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hHf : Integrable (fun x => Real.negMulLog (f x)) μ)
    (hHg : Integrable (fun x => Real.negMulLog (g x)) μ)
    (hfm : (∫ x, f x ∂μ) = 1) (hgm : (∫ x, g x ∂μ) = 1) :
    c * (∫ x, Real.negMulLog (f x) ∂μ) +
        (1 - c) * (∫ x, Real.negMulLog (g x) ∂μ) ≤
      (∫ x, Real.negMulLog (c * f x + (1 - c) * g x) ∂μ) ∧
    (∫ x, Real.negMulLog (c * f x + (1 - c) * g x) ∂μ) ≤
      c * (∫ x, Real.negMulLog (f x) ∂μ) +
        (1 - c) * (∫ x, Real.negMulLog (g x) ∂μ) + Real.binEntropy c := by
  have hmix := integrable_negMulLog_mix hc hc1 hf0 hg0 hf hg hHf hHg
  constructor
  · have h := integral_mono_ae ((hHf.const_mul c).add (hHg.const_mul (1 - c))) hmix
      (by
        filter_upwards [hf0, hg0] with x hfx hgx
        exact (Real.negMulLog_mix_bounds hc hc1 hfx hgx).1)
    simp only [Pi.add_apply] at h
    rwa [integral_add (hHf.const_mul c) (hHg.const_mul (1 - c)),
      integral_const_mul, integral_const_mul] at h
  · have hcf := integrable_negMulLog_const_mul c hf hHf
    have hcg := integrable_negMulLog_const_mul (1 - c) hg hHg
    have h := integral_mono_ae hmix (hcf.add hcg) (by
      filter_upwards [hf0, hg0] with x hfx hgx
      exact Real.negMulLog_add_le (mul_nonneg hc hfx)
        (mul_nonneg (sub_nonneg.mpr hc1) hgx))
    simp only [Pi.add_apply] at h
    rw [integral_add hcf hcg, integral_negMulLog_const_mul c hf hHf,
      integral_negMulLog_const_mul (1 - c) hg hHg, hfm, hgm,
      one_mul, one_mul] at h
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    linarith
/-- Absolute integrability of the logarithm under the actual density measure is
exactly finite absolute entropy at the reference measure. Zero densities are allowed. -/
theorem integrable_log_withDensity_iff (hf : AEMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f) :
    Integrable (fun x => Real.log (f x)) (μ.withDensity (fun x => ENNReal.ofReal (f x))) ↔
      Integrable (fun x => Real.negMulLog (f x)) μ := by
  rw [integrable_withDensity_iff_integrable_smul₀' hf.ennreal_ofReal (by simp)]
  have h : (fun x => (ENNReal.ofReal (f x)).toReal • Real.log (f x)) =ᵐ[μ]
      (fun x => -Real.negMulLog (f x)) := by
    filter_upwards [hf0] with x hx
    simp [ENNReal.toReal_ofReal hx, Real.negMulLog, smul_eq_mul]
  rw [integrable_congr h]
  exact integrable_neg_iff

/-- The density-integrand entropy equals the negative log-density expectation under
its actual `withDensity` measure. Finiteness is recorded separately by the preceding iff. -/
theorem integral_negMulLog_eq_neg_integral_log_withDensity
    (hf : AEMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f) :
    (∫ x, Real.negMulLog (f x) ∂μ) =
      -(∫ x, Real.log (f x) ∂μ.withDensity (fun x => ENNReal.ofReal (f x))) := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.ennreal_ofReal (by simp)]
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [hf0] with x hx
  simp [ENNReal.toReal_ofReal hx, Real.negMulLog, smul_eq_mul]
end MeasureTheory
