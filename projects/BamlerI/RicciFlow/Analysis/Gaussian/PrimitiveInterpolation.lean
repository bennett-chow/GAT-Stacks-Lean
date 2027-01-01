/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.PrimitiveLp
import RicciFlow.Analysis.Interpolation.OneTwo

/-!
# The lower-exponent Gaussian primitive bound

Interpolation applies to the same actual Gaussian primitive operator, using its
unscaled mean atom. The input measure has mass two. The powered coefficient is
continuous, with values sqrt(pi) at one and two at two. This Gaussian estimate
is an analytic dependency of the geometric Section 11 theorem, not its transfer
to a conjugate-kernel measure.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace RicciFlow.Analysis.Gaussian

/-- The continuous powered coefficient on the lower-exponent branch. -/
def gaussianPrimitiveLowerCoefficient (p : ℝ) : ℝ :=
  Real.pi ^ (1 - p / 2) * (2 : ℝ) ^ (p - 1)

/-- Continuity includes both sharp endpoints. -/
theorem continuous_gaussianPrimitiveLowerCoefficient :
    Continuous gaussianPrimitiveLowerCoefficient := by
  unfold gaussianPrimitiveLowerCoefficient
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  fun_prop

/-- The first endpoint is the genuine L1 coefficient. -/
theorem gaussianPrimitiveLowerCoefficient_one :
    gaussianPrimitiveLowerCoefficient 1 = Real.sqrt Real.pi := by
  simp only [gaussianPrimitiveLowerCoefficient, sub_self, Real.rpow_zero, mul_one]
  rw [Real.sqrt_eq_rpow]
  congr 1
  norm_num

/-- The second endpoint is the genuine powered L2 coefficient. -/
theorem gaussianPrimitiveLowerCoefficient_two : gaussianPrimitiveLowerCoefficient 2 = 2 := by
  norm_num [gaussianPrimitiveLowerCoefficient]

/-- The sharp interpolated bound for every actual L2 input, including the endpoints. -/
theorem gaussianPrimitiveL2_lpNorm_le {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2)
    (f : Lp ℂ 2 gaussianMeanMeasure) :
    lpNorm (gaussianPrimitiveL2 f) (ENNReal.ofReal p) (gaussianReal 0 2) ≤
      (Real.sqrt Real.pi) ^ (2 / p - 1) * (Real.sqrt 2) ^ (2 - 2 / p) *
        lpNorm f (ENNReal.ofReal p) gaussianMeanMeasure :=
  gaussianPrimitiveL2.lpNorm_le_interpolation_one_two_of_mem_Icc
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) gaussianPrimitiveL2_l1_le
    norm_gaussianPrimitiveL2_le hp f

private theorem lower_coefficient_identity {p : ℝ} (hp : 0 < p) :
    ((Real.sqrt Real.pi) ^ (2 / p - 1) * (Real.sqrt 2) ^ (2 - 2 / p)) ^ p =
      gaussianPrimitiveLowerCoefficient p := by
  rw [Real.mul_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
    ← Real.rpow_mul (Real.sqrt_nonneg _), ← Real.rpow_mul (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  unfold gaussianPrimitiveLowerCoefficient
  congr 2 <;> field_simp

/-- The actual operator bound in powered form, with the continuous lower coefficient. -/
theorem gaussianPrimitiveL2_rpow_lpNorm_le {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2)
    (f : Lp ℂ 2 gaussianMeanMeasure) :
    lpNorm (gaussianPrimitiveL2 f) (ENNReal.ofReal p) (gaussianReal 0 2) ^ p ≤
      gaussianPrimitiveLowerCoefficient p *
        lpNorm f (ENNReal.ofReal p) gaussianMeanMeasure ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp.1
  have h := Real.rpow_le_rpow lpNorm_nonneg (gaussianPrimitiveL2_lpNorm_le hp f) hp0.le
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) lpNorm_nonneg,
    lower_coefficient_identity hp0] at h
  exact h

/-- Actual smooth compactly supported derivative data and any complex mean are
identified with the SAME primitive before interpolation is applied. -/
theorem gaussianCenteredPrimitive_rpow_lpNorm_le {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2)
    {v : ℝ → ℂ} (hv : ContDiff ℝ 1 v) (hs : HasCompactSupport v) (m : ℂ) :
    lpNorm (fun x => gaussianCenteredPrimitive v x + m) (ENNReal.ofReal p) (gaussianReal 0 2) ^ p ≤
      gaussianPrimitiveLowerCoefficient p *
        lpNorm (gaussianMeanData v m) (ENNReal.ofReal p) gaussianMeanMeasure ^ p := by
  have hi : MemLp v 2 (gaussianReal 0 2) := hv.continuous.memLp_of_hasCompactSupport hs
  have h := gaussianPrimitiveL2_rpow_lpNorm_le hp
    ((gaussianMeanData_memLp hi m).toLp (gaussianMeanData v m))
  have hout := congrArg ENNReal.toReal
    (eLpNorm_congr_ae (p := ENNReal.ofReal p) (gaussianPrimitiveL2_apply hv hs m))
  have hin := congrArg ENNReal.toReal
    (eLpNorm_congr_ae (p := ENNReal.ofReal p) (gaussianMeanData_memLp hi m).coeFn_toLp)
  rw [toReal_eLpNorm, toReal_eLpNorm] at hout hin
  rwa [hout, hin] at h

end RicciFlow.Analysis.Gaussian
