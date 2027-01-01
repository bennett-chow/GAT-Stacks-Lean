/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Integrating the perturbed quadratic cone distance equation away from the vertex. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace DifferentialGeometry

/-- Variation of constants for the radial squared-distance equation. All errors
are lower integrals, allowing a measurable majorant or an infinite bound. -/
theorem enorm_quadratic_dilation_error_le {d : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) (hd : AbsolutelyContinuousOnInterval d a 1) (A B : ℝ) :
    ‖d a ^ 2 - (a * d 1 ^ 2 + (a^2-a)*A + (1-a)*B)‖ₑ ≤
      ENNReal.ofReal a⁻¹ * ∫⁻ s in Icc a 1,
        ‖2*s*(d s * deriv d s) - (d s ^ 2 + s^2*A - B)‖ₑ := by
  let F := fun s => (d s ^ 2 - B) * s⁻¹ - s*A
  let H := fun s => 2*s*(d s * deriv d s) - (d s ^ 2 + s^2*A - B)
  have hi : ContDiffOn ℝ 1 (fun s : ℝ => s⁻¹) (uIcc a 1) :=
    contDiffOn_id.inv (fun s hs => by rw [uIcc_of_le ha'] at hs; exact (ha.trans_le hs.1).ne')
  have hlin : ContDiff ℝ 1 (fun s : ℝ => s*A) := contDiff_id.mul contDiff_const
  have hB : AbsolutelyContinuousOnInterval (fun _ : ℝ => B) a 1 :=
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => B) (uIcc a 1)).absolutelyContinuousOnInterval
  have hF : AbsolutelyContinuousOnInterval F a 1 := by
    simpa only [F, pow_two] using!
      ((((hd.mul hd).sub hB).mul
        hi.absolutelyContinuousOnInterval).sub hlin.contDiffOn.absolutelyContinuousOnInterval)
  have hsol : d a ^ 2 - (a * d 1 ^ 2 + (a^2-a)*A + (1-a)*B) = a * (F a - F 1) := by
    dsimp only [F]
    field_simp
    ring
  have hftc := hF.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ha', restrict_Ioc_eq_restrict_Icc] at hftc
  have hnorm : ‖F a - F 1‖ₑ ≤ ∫⁻ s in Icc a 1, ‖deriv F s‖ₑ := by
    rw [enorm_sub_rev, ← hftc]
    exact enorm_integral_le_lintegral_enorm _
  have hdiff : (∫⁻ s in Icc a 1, ‖deriv F s‖ₑ) ≤
      ENNReal.ofReal (a⁻¹ ^ 2) * ∫⁻ s in Icc a 1, ‖H s‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hd.ae_differentiableAt, ae_restrict_mem measurableSet_Icc]
      with s hs hsI
    have hs0 := ha.trans_le hsI.1
    have hd' := (hs (show s ∈ (uIcc a 1) by rwa [uIcc_of_le ha'])).hasDerivAt
    have hder : HasDerivAt F ((s⁻¹ ^ 2) * H s) s := by
      have hh := ((((hd'.pow 2).sub_const B).mul ((hasDerivAt_id s).inv hs0.ne')).sub
        ((hasDerivAt_id s).mul_const A))
      convert hh using 1
      · rfl
      · simp only [H, id_eq, Pi.pow_apply, Pi.inv_apply]
        field_simp
        ring
    rw [hder.deriv, enorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (inv_nonneg.mpr hs0.le) ((inv_le_inv₀ hs0 ha).mpr hsI.1) 2)) le_rfl
  rw [hsol, enorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos ha]
  apply (mul_le_mul' le_rfl (hnorm.trans hdiff)).trans_eq
  rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, pow_two, ← mul_assoc,
    mul_inv_cancel₀ ha.ne', one_mul]

end DifferentialGeometry
