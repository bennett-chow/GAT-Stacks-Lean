/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # The ordinary iterated squared integral of a genuine spacetime L2 function -/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace RicciFlow.VolumeDichotomy

/-- Native Tonelli recovers the iterated squared moment from spacetime L2. -/
theorem memLp_two_iterated_lintegral_lt_top
    {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (τ : Measure T) (σ : Measure X) [SFinite σ]
    (f : T × X → ℝ) (hf : MemLp f 2 (τ.prod σ)) :
    (∫⁻ t, ∫⁻ x, ENNReal.ofReal ((f (t,x)) ^ 2) ∂σ ∂τ) < ⊤ := by
  have hh := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (by norm_num) hf.aestronglyMeasurable
  have heq : eLpNorm f 2 (τ.prod σ) ^ 2 =
      ∫⁻ z, ENNReal.ofReal ((f z) ^ 2) ∂τ.prod σ := by
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two,
      Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] using hh
  have hfin := heq.symm.trans_lt (ENNReal.pow_lt_top hf.eLpNorm_lt_top)
  have ht := lintegral_prod (fun z : T × X => ENNReal.ofReal ((f z) ^ 2))
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (hf.aestronglyMeasurable.aemeasurable.pow_const 2))
  exact ht.symm.trans_lt hfin

end RicciFlow.VolumeDichotomy
