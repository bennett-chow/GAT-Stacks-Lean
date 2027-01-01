/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Quantitative small-set bounds from higher integrability

Finiteness is checked before taking real parts of extended norms or measures.
The estimates do not require the restricted set to be measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace MeasureTheory
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

/-- Restriction from a higher exponent gains a power of the set's measure. -/
theorem lpNorm_restrict_le_mul_rpow_measure
    {μ : Measure α} {f : α → E} {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (s : Set α) (hs : μ s ≠ ⊤) :
    lpNorm f (ENNReal.ofReal q) (μ.restrict s) ≤
      lpNorm f (ENNReal.ofReal p) μ * (μ.real s) ^ (1 / q - 1 / p) := by
  have hp : 0 < p := hq.trans_le hqp
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (ENNReal.ofReal_le_ofReal hqp) (hf.restrict s).aestronglyMeasurable
  have hh : eLpNorm f (ENNReal.ofReal q) (μ.restrict s) ≤
      eLpNorm f (ENNReal.ofReal p) μ * μ s ^ (1 / q - 1 / p) := calc
    _ ≤ eLpNorm f (ENNReal.ofReal p) (μ.restrict s) * μ s ^ (1 / q - 1 / p) := by
      simpa only [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq.le,
        ENNReal.toReal_ofReal hp.le] using he
    _ ≤ _ := mul_le_mul_left (eLpNorm_mono_measure f Measure.restrict_le_self) _
  have hfin : eLpNorm f (ENNReal.ofReal p) μ * μ s ^ (1 / q - 1 / p) ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hq hqp)) hs)
  simpa only [lpNorm, Measure.real, ENNReal.toReal_mul, ENNReal.toReal_rpow] using
    ENNReal.toReal_mono hfin hh

/-- The square of the real L2 norm is the actual squared-norm integral. -/
theorem lpNorm_two_sq_eq_integral_norm_sq {μ : Measure α} {f : α → E}
    (hf : MemLp f 2 μ) : lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg ‖f x‖)]

/-- A higher Lp bound controls squared-norm energy on every finite-mass set. -/
theorem setIntegral_norm_sq_le_lpNorm_sq_mul_rpow_measure
    {μ : Measure α} {f : α → E} {p : ℝ} (hp : 2 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (s : Set α) (hs : μ s ≠ ⊤) :
    (∫ x in s, ‖f x‖ ^ 2 ∂μ) ≤
      lpNorm f (ENNReal.ofReal p) μ ^ 2 * (μ.real s) ^ (1 - 2 / p) := by
  let : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs.lt_top⟩
  have hf2 : MemLp f 2 (μ.restrict s) := by
    convert (hf.restrict s).mono_exponent (ENNReal.ofReal_le_ofReal hp) using 1
    norm_num
  have hh := lpNorm_restrict_le_mul_rpow_measure (by norm_num : (0 : ℝ) < 2) hp hf s hs
  norm_num only [ENNReal.ofReal_ofNat] at hh
  have hsq := (sq_le_sq₀ lpNorm_nonneg
    (mul_nonneg lpNorm_nonneg (Real.rpow_nonneg measureReal_nonneg _))).mpr hh
  rw [lpNorm_two_sq_eq_integral_norm_sq hf2, mul_pow] at hsq
  have hexp : ((μ.real s) ^ (1 / 2 - 1 / p)) ^ 2 = (μ.real s) ^ (1 - 2 / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg]
    congr 1
    ring
  rwa [hexp] at hsq

end MeasureTheory
