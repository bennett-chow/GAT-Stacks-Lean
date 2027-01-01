/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import RicciFlow.MeasureTheory.Information.EntropyPower
import RicciFlow.Analysis.Integration.SmoothParameterDerivative
/-!
# Real power means and entropy derivatives

Actual power integrals under a finite probability measure on a compact sample
manifold. The sharp scalar estimate includes zero entropy and zero speed.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
namespace MeasureTheory
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- Positive smooth functions admit actual joint smoothness in the real power and sample. -/
theorem contMDiff_rpow_parameter (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hpos : ∀ y, 0 < φ y) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => φ q.2 ^ q.1) := by
  have hl : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (φ y)) := by
    intro y
    exact (Real.contDiffAt_log.mpr (hpos y).ne').comp_contMDiffAt hφ.contMDiffAt
  have hh := (hl.comp contMDiff_snd).mul contMDiff_fst
  have he := Real.contDiff_exp.contMDiff.comp hh
  simpa only [Function.comp_def,Pi.mul_apply,Real.rpow_def_of_pos (hpos _)] using he

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The actual real-power integral differentiates under a fixed finite measure. -/
theorem hasDerivAt_integral_rpow (μ : Measure M) [IsFiniteMeasure μ]
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ y, 0 < φ y) (q : ℝ) :
    HasDerivAt (fun p => ∫ y, φ y ^ p ∂μ) (∫ y, φ y ^ q * Real.log (φ y) ∂μ) q := by
  have h := DifferentialGeometry.Analysis.hasDerivAt_integral_of_contMDiffOn
    μ isOpen_univ (fun z : ℝ × M => φ z.2 ^ z.1)
    ((contMDiff_rpow_parameter φ hφ hpos).contMDiffOn) (mem_univ q)
  simpa only [(Real.hasStrictDerivAt_const_rpow (hpos _) q).hasDerivAt.deriv] using h

/-- Derivative of the actual logarithmic power mean is its normalized tilted entropy. -/
theorem hasDerivAt_log_power_mean (μ : Measure M) [IsProbabilityMeasure μ]
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ y, 0 < φ y)
    {q : ℝ} (hq : q ≠ 0) :
    let Z := ∫ y, φ y ^ q ∂μ
    HasDerivAt (fun p => Real.log (∫ y, φ y ^ p ∂μ) / p)
      ((∫ y, (φ y ^ q / Z) * Real.log (φ y ^ q / Z) ∂μ) / q ^ 2) q := by
  let Z := ∫ y, φ y ^ q ∂μ
  have hc : Continuous (fun y => φ y ^ q) :=
    hφ.continuous.rpow_const (fun y => Or.inl (hpos y).ne')
  have hp (y : M) : 0 < φ y ^ q := Real.rpow_pos_of_pos (hpos y) q
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hZ : 0 < Z := by
    apply (integral_pos_iff_support_of_nonneg (fun y => (hp y).le) hi).mpr
    have hs : Function.support (fun y => φ y ^ q) = univ := by
      ext y
      simp only [Function.mem_support,ne_eq,(hp y).ne',not_false_eq_true,mem_univ]
    simp only [hs,measure_univ,zero_lt_one]
  have h := ((hasDerivAt_integral_rpow μ φ hφ hpos q).log hZ.ne').div (hasDerivAt_id q) hq
  have he := integral_normalized_mul_log (μ := μ) (fun y => φ y ^ q) hc hp hZ (rfl : _ = Z)
  have heq : (∫ y, φ y ^ q * Real.log (φ y ^ q) ∂μ) =
      q * ∫ y, φ y ^ q * Real.log (φ y) ∂μ := by
    simp_rw [Real.log_rpow (hpos _)]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [heq] at he
  simp only [id_eq,mul_one] at h
  change HasDerivAt (fun p => Real.log (∫ y, φ y ^ p ∂μ) / p)
    (((∫ y, φ y ^ q * Real.log (φ y) ∂μ) / Z * q - Real.log Z) / q ^ 2) q at h
  change HasDerivAt (fun p => Real.log (∫ y, φ y ^ p ∂μ) / p)
    ((∫ y, (φ y ^ q / Z) * Real.log (φ y ^ q / Z) ∂μ) / q ^ 2) q
  rw [he]
  convert h using 1
  field_simp
end MeasureTheory

set_option autoImplicit false
namespace Real
/-- The sharp scalar Young bound underlying exponent-path heat interpolation. -/
theorem entropy_path_young {τ c q S E d : ℝ}
    (hτ : 0 < τ) (hc : 0 < c) (hq : 0 < q) (hS : 0 ≤ S) (hE : 0 ≤ E)
    (hd : τ * d ^ 2 ≤ E * S) :
    -S/(4 * τ * c) ≤ d/q + c * E/q ^ 2 := by
  have hcore : 0 ≤ S * q ^ 2 + 4 * τ * c * q * d + 4 * τ * c ^ 2 * E := by
    rcases hS.eq_or_lt with hzero | hpos
    · have hS0 : S = 0 := hzero.symm
      have hd0 : d = 0 := by
        have : d ^ 2 ≤ 0 := by nlinarith [sq_nonneg d]
        nlinarith [sq_nonneg d]
      rw [hS0,hd0]
      positivity
    · have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4 * τ * c ^ 2 by positivity)
      have hs := sq_nonneg (2 * τ * c * d+q * S)
      have hh : 0 ≤ S * (S * q ^ 2+4 * τ * c * q * d+4 * τ * c ^ 2 * E) := by nlinarith only [hm,hs]
      exact nonneg_of_mul_nonneg_right hh hpos
  have heq : d/q + c * E/q ^ 2 + S/(4 * τ * c) =
      (S * q ^ 2+4 * τ * c * q * d+4 * τ * c ^ 2 * E)/(4 * τ * c * q ^ 2) := by
    field_simp
    ring
  have hh : 0 ≤ d/q + c * E/q ^ 2 + S/(4 * τ * c) := by
    rw [heq]
    exact div_nonneg hcore (by positivity)
  rw [neg_div]
  linarith
end Real
