/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Derivatives and range of Gaussian cumulative distributions
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory
/-- The nondegenerate Gaussian CDF is the integral of its density over a lower half-line. -/
theorem cdf_gaussianReal_eq_integral (m : ℝ) {v : NNReal} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal m v) x = ∫ y in Iic x, gaussianPDFReal m v y := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral m hv]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun y => gaussianPDFReal_nonneg m v y))
/-- The derivative of a nondegenerate Gaussian CDF is its density. -/
theorem hasDerivAt_cdf_gaussianReal (m : ℝ) {v : NNReal} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (cdf (gaussianReal m v)) (gaussianPDFReal m v x) x := by
  have hc : Continuous (gaussianPDFReal m v) := by
    unfold gaussianPDFReal
    fun_prop
  have hd := (intervalIntegral.integral_hasDerivAt_right
    ((integrable_gaussianPDFReal m v).intervalIntegrable (a := 0) (b := x))
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
      (cdf (gaussianReal m v) 0)
  convert hd using 1
  · ext y
    rw [cdf_gaussianReal_eq_integral m hv y, cdf_gaussianReal_eq_integral m hv 0,
      ← intervalIntegral.integral_Iic_sub_Iic
        (integrable_gaussianPDFReal m v).integrableOn
        (integrable_gaussianPDFReal m v).integrableOn]
    ring
/-- A nondegenerate Gaussian CDF is continuous. -/
theorem continuous_cdf_gaussianReal (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    Continuous (cdf (gaussianReal m v)) :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_cdf_gaussianReal m hv x).continuousAt)
/-- A nondegenerate Gaussian CDF is strictly increasing. -/
theorem strictMono_cdf_gaussianReal (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    StrictMono (cdf (gaussianReal m v)) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_cdf_gaussianReal m hv x).deriv]
  exact gaussianPDFReal_pos m v x hv
/-- A nondegenerate Gaussian CDF takes values strictly between zero and one. -/
theorem cdf_gaussianReal_mem_Ioo (m : ℝ) {v : NNReal} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal m v) x ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · exact (cdf_nonneg (gaussianReal m v) (x-1)).trans_lt
      (strictMono_cdf_gaussianReal m hv (by linarith : x-1 < x))
  · exact (strictMono_cdf_gaussianReal m hv (by linarith : x < x+1)).trans_le
      (cdf_le_one (gaussianReal m v) (x+1))
end ProbabilityTheory
