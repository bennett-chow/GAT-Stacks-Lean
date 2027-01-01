/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Integral.MeanSquareDeviation

/-! # Variance comparison for dominated measures

The two averages need not agree. Minimization of the squared distance to a
constant gives the comparison with one measure factor, without a lower bound.
-/

noncomputable section
open MeasureTheory
namespace DifferentialGeometry.Analysis

/-- Domination of finite measures controls their actual Hilbert-valued variances. -/
theorem integral_norm_sub_average_sq_le_of_measure_le
    {X V : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {f : X → V} (hf : MemLp f 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hle : ν ≤ ENNReal.ofReal C • μ) :
    (∫ x, ‖f x - ⨍ y, f y ∂ν‖ ^ 2 ∂ν) ≤
      C * ∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ := by
  have hfC := hf.smul_measure (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top
  have hmin := integral_norm_sub_average_sq_le_integral_norm_sub_sq
    (hfC.mono_measure hle) (⨍ y, f y ∂μ)
  have hsq : Integrable (fun x => ‖f x - ⨍ y, f y ∂μ‖ ^ 2) (ENNReal.ofReal C • μ) :=
    ((hf.sub (memLp_const _)).norm.integrable_sq).smul_measure ENNReal.ofReal_ne_top
  have hh := integral_mono_measure hle
    (Filter.Eventually.of_forall fun x => sq_nonneg ‖f x - ⨍ y, f y ∂μ‖) hsq
  rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul] at hh
  exact hmin.trans hh

end DifferentialGeometry.Analysis
