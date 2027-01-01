/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Positive power norms on compact probability spaces -/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MeasureTheory
variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsProbabilityMeasure μ]
/-- Exact logarithmic representation of the actual positive finite power norm. -/
theorem lpNorm_eq_exp_log_integral_of_pos {f : M → ℝ} (hf : Continuous f)
    (hpos : ∀ y, 0 < f y) {p : ℝ} (hp : 0 < p) :
    lpNorm f (ENNReal.ofReal p) μ =
      Real.exp (Real.log (∫ y, (f y) ^ p ∂μ) / p) := by
  have hc := hf.rpow_const (fun y => Or.inl (hpos y).ne') (p := p)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hZ : 0 < ∫ y, (f y) ^ p ∂μ := by
    apply (integral_pos_iff_support_of_nonneg
      (fun y => (Real.rpow_pos_of_pos (hpos y) p).le) hi).mpr
    have hs : Function.support (fun y => (f y) ^ p) = univ := by
      ext y
      simp only [Function.mem_support,ne_eq,(Real.rpow_pos_of_pos (hpos y) p).ne',
        not_false_eq_true,mem_univ]
    simp only [hs,measure_univ,zero_lt_one]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable,ENNReal.toReal_ofReal hp.le]
  simp_rw [Real.norm_eq_abs,abs_of_pos (hpos _)]
  rw [Real.rpow_def_of_pos hZ]
  rfl

omit [TopologicalSpace M] [CompactSpace M] [BorelSpace M] in
/-- Probability power norms are monotone when the larger norm is finite. -/
theorem lpNorm_mono_exponent_of_memLp {f : M → ℝ} {p q : ENNReal}
    (hf : MemLp f q μ) (hpq : p ≤ q) : lpNorm f p μ ≤ lpNorm f q μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hpq)
end MeasureTheory
