/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.PowerNorm
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupportDerivative
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Entropy derivatives of actual finite power norms -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
/-- Continuous positive compactly supported bases suffice for real exponent differentiation. -/
lemma hasDerivAt_integral_rpow_of_continuous {f : X → ℝ}
    (hf : Continuous f) (hpos : ∀ x, 0 < f x) (q : ℝ) :
    HasDerivAt (fun p => ∫ x, (f x) ^ p ∂μ)
      (∫ x, (f x) ^ q * Real.log (f x) ∂μ) q := by
  have hc : Continuous (fun z : ℝ × X => (f z.2) ^ z.1) :=
    (hf.comp continuous_snd).rpow continuous_fst (fun z => Or.inl (hpos z.2).ne')
  have hd : Continuous (fun z : ℝ × X => (f z.2) ^ z.1 * Real.log (f z.2)) :=
    hc.mul ((hf.comp continuous_snd).log (fun z => (hpos z.2).ne'))
  exact DifferentialGeometry.Analysis.hasDerivAt_integral_of_compact_support
    isOpen_univ isCompact_univ (fun _ _ _ hx => (hx (mem_univ _)).elim)
    hc.continuousOn hd.continuousOn
    (fun p _ x => (Real.hasStrictDerivAt_const_rpow (hpos x) p).hasDerivAt) (mem_univ q)
end MeasureTheory
namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
/-- The square of the actual finite power norm has its entropy derivative. -/
lemma hasDerivAt_lpNorm_sq_of_pos_continuous {f : X → ℝ}
    (hf : Continuous f) (hpos : ∀ x, 0 < f x) {q : ℝ} (hq : 0 < q) :
    let Z := ∫ x, (f x) ^ q ∂μ
    HasDerivAt (fun p => (lpNorm f (ENNReal.ofReal p) μ) ^ 2)
      (2 * (lpNorm f (ENNReal.ofReal q) μ) ^ 2 / (q ^ 2 * Z) *
        ((∫ x, (f x) ^ q * Real.log ((f x) ^ q) ∂μ) - Z * Real.log Z)) q := by
  let Z := ∫ x, (f x) ^ q ∂μ
  have hc := hf.rpow_const (fun x => Or.inl (hpos x).ne') (p := q)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hZ : 0 < Z := by
    apply (integral_pos_iff_support_of_nonneg
      (fun x => (Real.rpow_pos_of_pos (hpos x) q).le) hi).mpr
    have hs : Function.support (fun x => (f x) ^ q) = univ := by
      ext x
      simp only [Function.mem_support, ne_eq, (Real.rpow_pos_of_pos (hpos x) q).ne',
        not_false_eq_true, mem_univ]
    simp only [hs, measure_univ, zero_lt_one]
  have heq (p : ℝ) (hp : 0 < p) :
      Real.exp (2 * (Real.log (∫ x, (f x) ^ p ∂μ) / p)) =
        (lpNorm f (ENNReal.ofReal p) μ) ^ 2 := by
    rw [lpNorm_eq_exp_log_integral_of_pos hf hpos hp, pow_two, ← Real.exp_add]
    congr 1
    ring
  have he : (∫ x, (f x) ^ q * Real.log ((f x) ^ q) ∂μ) =
      q * ∫ x, (f x) ^ q * Real.log (f x) ∂μ := by
    simp_rw [Real.log_rpow (hpos _)]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hd := ((((hasDerivAt_integral_rpow_of_continuous hf hpos q).log hZ.ne').div
    (hasDerivAt_id q) hq.ne').const_mul 2).exp
  simp only [Pi.div_apply, id_eq, mul_one] at hd
  rw [heq q hq] at hd
  have hsame : (fun p => (lpNorm f (ENNReal.ofReal p) μ) ^ 2) =ᶠ[𝓝 q]
      (fun p => Real.exp (2 * (Real.log (∫ x, (f x) ^ p ∂μ) / p))) := by
    filter_upwards [Ioi_mem_nhds hq] with p hp
    exact (heq p hp).symm
  have hout := hd.congr_of_eventuallyEq hsame
  rw [he]
  have hZ0 : (∫ x, (f x) ^ q ∂μ) ≠ 0 := hZ.ne'
  convert hout using 1
  field_simp [hZ0, hq.ne']
end MeasureTheory
