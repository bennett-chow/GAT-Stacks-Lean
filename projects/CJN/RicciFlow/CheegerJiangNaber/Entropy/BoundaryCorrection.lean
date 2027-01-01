/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The explicit boundary correction in localized entropy

The time integral is finite down to zero even though its totalized formula is
not continuous at zero. Positive-time differentiation is ordinary calculus.
These facts do not provide the geometric boundary-error estimate or its uniform
constant.
-/

open MeasureTheory Set

namespace CheegerJiangNaber

/-- The exponential cutoff-error profile is integrable over every positive
finite time interval, including the endpoint zero. -/
theorem entropyBoundaryError_intervalIntegrable (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => Real.exp (-1 / (100 * δ ^ 2 * s))) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 t) volume :=
    (intervalIntegrable_const (a := 0) (b := t)).1
  have hm : Measurable (fun s : ℝ => Real.exp (-1 / (100 * δ ^ 2 * s))) := by fun_prop
  apply hc.mono' hm.aestronglyMeasurable.restrict
  apply ae_restrict_of_forall_mem measurableSet_Ioc
  intro s hs
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg δ)) hs.1.le)

/-- The boundary-error integral lies between zero and the elapsed time. -/
theorem entropyBoundaryError_integral_bounds (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (∫ s in (0 : ℝ)..t, Real.exp (-1 / (100 * δ ^ 2 * s))) ∧
      (∫ s in (0 : ℝ)..t, Real.exp (-1 / (100 * δ ^ 2 * s))) ≤ t := by
  refine ⟨intervalIntegral.integral_nonneg_of_forall ht (fun s => (Real.exp_pos _).le), ?_⟩
  have hh := intervalIntegral.integral_mono_on ht (entropyBoundaryError_intervalIntegrable δ ht)
    (intervalIntegrable_const (c := (1 : ℝ))) (fun s hs =>
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg δ)) hs.1)))
  simpa using hh

/-- At a positive time and positive cutoff scale, the boundary correction has
the derivative appearing in the local entropy inequality. -/
theorem hasDerivAt_entropyBoundaryCorrection {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (C : ℝ) :
    HasDerivAt (fun u => C * δ ^ 2 * ∫ s in (0 : ℝ)..u,
      Real.exp (-1 / (100 * δ ^ 2 * s)))
      (C * δ ^ 2 * Real.exp (-1 / (100 * δ ^ 2 * t))) t := by
  have hc : ContinuousAt (fun s : ℝ => Real.exp (-1 / (100 * δ ^ 2 * s))) t := by
    fun_prop (disch := positivity)
  have hm : StronglyMeasurable (fun s : ℝ => Real.exp (-1 / (100 * δ ^ 2 * s))) :=
    (by fun_prop : Measurable _).stronglyMeasurable
  exact (intervalIntegral.integral_hasDerivAt_right
    (entropyBoundaryError_intervalIntegrable δ ht.le) hm.stronglyMeasurableAtFilter hc).const_mul _

end CheegerJiangNaber
