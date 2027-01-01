/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Unweighted comparison on a potential sublevel set -/

set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory

/-- A negative exponential comparison transfers the entire restricted
measure on a sublevel set. Neither measure needs to be finite, and the
comparison coefficient may be infinite. -/
theorem restrict_sublevel_le_of_exp_neg_withDensity_le
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {f : X → ℝ} {C : ℝ≥0∞}
    (hf : Measurable f)
    (h : μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-f x))) ≤ C • ν) (Z : ℝ) :
    μ.restrict {x | f x ≤ Z} ≤ (ENNReal.ofReal (Real.exp Z) * C) • ν := by
  classical
  let A := {x | f x ≤ Z}
  let w := fun x => ENNReal.ofReal (Real.exp (-f x))
  have hA : MeasurableSet A := measurableSet_le hf measurable_const
  have hw : A.indicator 1 ≤ᵐ[μ] ENNReal.ofReal (Real.exp Z) • w := by
    filter_upwards with x
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx, Pi.one_apply, Pi.smul_apply, smul_eq_mul, w]
      rw [← ENNReal.ofReal_mul (Real.exp_pos Z).le, ← Real.exp_add]
      have he : (1 : ℝ) ≤ Real.exp (Z + -f x) :=
        Real.one_le_exp_iff.mpr (sub_nonneg.mpr hx)
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal he
    · simp only [indicator_of_notMem hx, Pi.smul_apply, smul_eq_mul]
      exact bot_le
  have hfirst : μ.restrict A ≤ ENNReal.ofReal (Real.exp Z) • μ.withDensity w := by
    rw [← withDensity_indicator_one hA, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    exact withDensity_mono hw
  have hsecond : ENNReal.ofReal (Real.exp Z) • μ.withDensity w ≤
      ENNReal.ofReal (Real.exp Z) • (C • ν) := by
    apply Measure.le_iff.mpr
    intro B hB
    simpa only [Measure.smul_apply, smul_eq_mul] using
      mul_le_mul_right ((Measure.le_iff.mp h) B hB) (ENNReal.ofReal (Real.exp Z))
  exact (hfirst.trans hsecond).trans_eq (smul_smul _ _ _)

end MeasureTheory
