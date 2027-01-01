/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-!
# Entropy and finite power norms

A positive continuous probability density on a compact probability space has
entropy bounded by its Renyi power expression and its actual real Lp norm.
The proof integrates the supporting-line inequality for log. The normalization
identity retains the true positive mass; no manifold or heat kernel is required.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Entropy of a positive continuous probability density is bounded by its
Renyi power expression, for every real exponent greater than one. -/
theorem integral_mul_log_le_log_integral_rpow
    (ρ : X → ℝ) (hρ : Continuous ρ) (hρpos : ∀ x, 0 < ρ x)
    (hm : (∫ x, ρ x ∂μ) = 1) {p : ℝ} (hp : 1 < p) :
    (∫ x, ρ x * Real.log (ρ x) ∂μ) ≤ Real.log (∫ x, (ρ x)^p ∂μ) / (p-1) := by
  let A := ∫ x, (ρ x)^p ∂μ
  have hi : Integrable ρ μ :=
    hρ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpow : Continuous (fun x => (ρ x)^p) := hρ.rpow_const (fun x => Or.inl (hρpos x).ne')
  have hpi : Integrable (fun x => (ρ x)^p) μ :=
    hpow.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlog : Integrable (fun x => ρ x * Real.log (ρ x)) μ :=
    (Real.continuous_mul_log.comp hρ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hA : 0 < A := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (Real.rpow_pos_of_pos (hρpos x) p).le) hpi]
    have he : Function.support (fun x => (ρ x)^p) = univ := by
      ext x
      simp only [Function.mem_support,ne_eq,(Real.rpow_pos_of_pos (hρpos x) p).ne',
        not_false_eq_true,mem_univ]
    simp only [he,measure_univ,zero_lt_one]
  have hpoint (x : X) :
      (p-1)*(ρ x * Real.log (ρ x)) - Real.log A * ρ x ≤ (ρ x)^p/A - ρ x := by
    have hv := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos (hρpos x) (p-1)) hA)
    rw [Real.log_div (Real.rpow_pos_of_pos (hρpos x) (p-1)).ne' hA.ne',
      Real.log_rpow (hρpos x)] at hv
    have he : ρ x * (ρ x)^(p-1) = (ρ x)^p := by
      calc
        _ = (ρ x)^(1 : ℝ) * (ρ x)^(p-1) := by rw [Real.rpow_one]
        _ = (ρ x)^(1+(p-1)) := (Real.rpow_add (hρpos x) 1 (p-1)).symm
        _ = (ρ x)^p := by congr 1; ring
    have hx := mul_le_mul_of_nonneg_left hv (hρpos x).le
    calc
      _ = ρ x * ((p-1)*Real.log (ρ x)-Real.log A) := by ring
      _ ≤ ρ x * ((ρ x)^(p-1)/A-1) := hx
      _ = (ρ x)^p/A-ρ x := by rw [mul_sub,mul_one,← mul_div_assoc,he]
  have hb := integral_mono ((hlog.const_mul (p-1)).sub (hi.const_mul (Real.log A)))
    ((hpi.div_const A).sub hi) hpoint
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (hlog.const_mul (p-1)) (hi.const_mul (Real.log A)),
    integral_const_mul,integral_const_mul,integral_sub (hpi.div_const A) hi,
    integral_div,hm] at hb
  change (p-1) * (∫ x, ρ x * Real.log (ρ x) ∂μ) - Real.log A * 1 ≤ A/A-1 at hb
  rw [div_self hA.ne'] at hb
  apply (le_div_iff₀ (sub_pos.mpr hp)).mpr
  nlinarith

/-- The Renyi entropy upper bound expressed using Mathlib's actual real Lp norm. -/
theorem integral_mul_log_le_log_lpNorm
    (ρ : X → ℝ) (hρ : Continuous ρ) (hρpos : ∀ x, 0 < ρ x)
    (hm : (∫ x, ρ x ∂μ) = 1) {p : ℝ} (hp : 1 < p) :
    (∫ x, ρ x * Real.log (ρ x) ∂μ) ≤
      p/(p-1) * Real.log (lpNorm ρ (ENNReal.ofReal p) μ) := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hpow : Continuous (fun x => (ρ x)^p) := hρ.rpow_const (fun x => Or.inl (hρpos x).ne')
  have hpi : Integrable (fun x => (ρ x)^p) μ :=
    hpow.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA : 0 < ∫ x, (ρ x)^p ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (Real.rpow_pos_of_pos (hρpos x) p).le) hpi]
    have he : Function.support (fun x => (ρ x)^p) = univ := by
      ext x
      simp only [Function.mem_support,ne_eq,(Real.rpow_pos_of_pos (hρpos x) p).ne',
        not_false_eq_true,mem_univ]
    simp only [he,measure_univ,zero_lt_one]
  have hn : lpNorm ρ (ENNReal.ofReal p) μ = (∫ x, (ρ x)^p ∂μ)^(p⁻¹) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hρ.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    congr 2
    funext x
    rw [Real.norm_eq_abs,abs_of_pos (hρpos x)]
  rw [hn,Real.log_rpow hA]
  have h := integral_mul_log_le_log_integral_rpow ρ hρ hρpos hm hp
  convert h using 1
  field_simp [hp0.ne']

/-- The entropy of a normalized positive density is the unnormalized entropy
minus its mass term, divided by its actual positive mass. -/
theorem integral_normalized_mul_log (f : X → ℝ) (hf : Continuous f)
    (hfpos : ∀ x, 0 < f x) {k : ℝ} (hk : 0 < k) (hm : (∫ x, f x ∂μ) = k) :
    (∫ x, (f x/k) * Real.log (f x/k) ∂μ) =
      ((∫ x, f x * Real.log (f x) ∂μ) - k * Real.log k) / k := by
  have hi : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlog : Integrable (fun x => f x * Real.log (f x)) μ :=
    (Real.continuous_mul_log.comp hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (x : X) : (f x/k) * Real.log (f x/k) =
      (f x * Real.log (f x))/k - (Real.log k/k) * f x := by
    rw [Real.log_div (hfpos x).ne' hk.ne']
    ring
  simp_rw [he]
  rw [integral_sub (hlog.div_const k) (hi.const_mul _),integral_div,integral_const_mul,hm]
  ring

end MeasureTheory
