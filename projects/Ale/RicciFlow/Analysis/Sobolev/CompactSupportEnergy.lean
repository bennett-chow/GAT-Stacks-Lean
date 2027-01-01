/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # A compact-support Sobolev estimate from scalar energy

Applying the existing first-order, exponent-one Sobolev inequality to the
square of a real function gives an exponent greater than two in every
dimension at least two. This weaker exponent suffices for Moser iteration.
The constant depends only on the model, its Haar measure and the exponent.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
namespace DifferentialGeometry.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The square of the `L^(2p)` norm of a compactly supported `C¹` real
function is bounded by its scalar energy, where `p` is conjugate to the
dimension. No Sobolev estimate is assumed as input. -/
theorem integral_norm_rpow_le_energy_of_hasCompactSupport
    (μ : Measure E) [IsAddHaarMeasure μ] {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    (∫ x, ‖f x‖ ^ (2 * (p : ℝ)) ∂μ) ^ ((p : ℝ)⁻¹) ≤
      (eLpNormLESNormFDerivOneConst μ p : ℝ) *
        ((∫ x, ‖f x‖ ^ 2 ∂μ) + ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) := by
  have hs : ContDiff ℝ 1 (fun x => f x ^ 2) := hf.pow 2
  have hcs : HasCompactSupport (fun x => f x ^ 2) :=
    hc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have hd := hf.continuous_fderiv one_ne_zero
  have hds := hs.continuous_fderiv one_ne_zero
  have hids : Integrable (fderiv ℝ (fun x => f x ^ 2)) μ :=
    hds.integrable_of_hasCompactSupport (hcs.fderiv (𝕜 := ℝ))
  have hc₂ : HasCompactSupport (fun x => ‖f x‖ ^ 2) :=
    hc.comp_left (g := fun y : ℝ => ‖y‖ ^ 2) (by simp)
  have hi : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    Continuous.integrable_of_hasCompactSupport (hf.continuous.norm.pow 2) hc₂
  have hcd : HasCompactSupport (fderiv ℝ f) := hc.fderiv (𝕜 := ℝ)
  have hcd₂ : HasCompactSupport (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
    hcd.comp_left (g := fun y : E →L[ℝ] ℝ => ‖y‖ ^ 2) (by simp)
  have hdi : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ :=
    Continuous.integrable_of_hasCompactSupport (hd.norm.pow 2) hcd₂
  have hsob := eLpNorm_le_eLpNorm_fderiv_one μ hs hcs hp
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (memLp_one_iff_integrable.mpr hids).eLpNorm_ne_top) hsob
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm,
    lpNorm_nnreal_eq_integral_norm_rpow hp.symm.pos.ne' hs.continuous.aestronglyMeasurable,
    toReal_eLpNorm, lpNorm_one_eq_integral_norm hds.aestronglyMeasurable] at hreal
  have heq : (fun x => ‖f x ^ 2‖ ^ (p : ℝ)) = fun x => ‖f x‖ ^ (2 * (p : ℝ)) := by
    funext x
    rw [norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [heq] at hreal
  refine hreal.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
  rw [← integral_add hi hdi]
  apply integral_mono hids.norm (hi.add hdi)
  intro x
  change ‖fderiv ℝ (fun y => f y ^ 2) x‖ ≤ ‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2
  rw [fderiv_fun_pow 2 (hf.differentiable one_ne_zero x)]
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, nsmul_eq_mul, norm_smul,
    norm_mul, Real.norm_ofNat]
  nlinarith [sq_nonneg (‖f x‖ - ‖fderiv ℝ f x‖)]

end DifferentialGeometry.Analysis.Sobolev
