/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Gaussian integral bounds for actual bounded vector-valued inputs

The Gaussian mass gives a linear bound in the input bound. Integrability of the
weighted input is a conclusion; measurability and a genuine almost-everywhere
input bound are the assumptions. The zero-dimensional model is included.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open MeasureTheory Filter
open scoped Topology
namespace GaussianFourier
variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integrability of the actual real Gaussian in any finite dimension. -/
theorem integrable_rexp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : V => Real.exp (-b * ‖v‖ ^ 2)) := by
  have hi := integrable_cexp_neg_mul_sq_norm_add
    (V := V) (b := (b : ℂ)) (show 0 < (b : ℂ).re from hb) 0 0
  convert hi.re using 1
  ext v
  simp [pow_two, Complex.exp_re, Complex.mul_re, Complex.mul_im]

/-- A bounded measurable input is Gaussian integrable, with the exact Gaussian
mass multiplying its uniform bound. -/
theorem integrable_rexp_smul_and_norm_integral_le {b B : ℝ} (hb : 0 < b)
    {f : V → F} (hf : AEStronglyMeasurable f)
    (hB : ∀ᵐ v, ‖f v‖ ≤ B) :
    Integrable (fun v : V => Real.exp (-b * ‖v‖ ^ 2) • f v) ∧
      ‖∫ v : V, Real.exp (-b * ‖v‖ ^ 2) • f v‖ ≤
        (Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) * B := by
  have hw := integrable_rexp_neg_mul_sq_norm (V := V) hb
  have hdom : ∀ᵐ v : V, ‖Real.exp (-b * ‖v‖ ^ 2) • f v‖ ≤
      Real.exp (-b * ‖v‖ ^ 2) * B := by
    filter_upwards [hB] with v hv
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
  refine ⟨(hw.mul_const B).mono' (hw.aestronglyMeasurable.smul hf) hdom, ?_⟩
  calc
    _ ≤ ∫ v : V, Real.exp (-b * ‖v‖ ^ 2) * B :=
      norm_integral_le_of_norm_le (hw.mul_const B) hdom
    _ = (Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) * B := by
      rw [integral_mul_const, integral_rexp_neg_mul_sq_norm hb]

/-- Restricting Gaussian averaging to a set preserves the full-mass
bound. The input needs measurability and a bound only on that set. -/
theorem integrableOn_rexp_smul_and_norm_setIntegral_le
    {b B : ℝ} (hb : 0 < b) (hBn : 0 ≤ B) {L : Set V}
    {f : V → F} (hf : AEStronglyMeasurable f (volume.restrict L))
    (hB : ∀ᵐ v ∂volume.restrict L, ‖f v‖ ≤ B) :
    IntegrableOn (fun v : V => Real.exp (-b * ‖v‖ ^ 2) • f v) L ∧
      ‖∫ v : V in L, Real.exp (-b * ‖v‖ ^ 2) • f v‖ ≤
        (Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) * B := by
  have hw := integrable_rexp_neg_mul_sq_norm (V := V) hb
  have hdom : ∀ᵐ v : V ∂volume.restrict L, ‖Real.exp (-b * ‖v‖ ^ 2) • f v‖ ≤
      Real.exp (-b * ‖v‖ ^ 2) * B := by
    filter_upwards [hB] with v hv
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
  refine ⟨(hw.mul_const B).restrict.mono'
    (hw.aestronglyMeasurable.restrict.smul hf) hdom, ?_⟩
  calc
    _ ≤ ∫ v : V in L, Real.exp (-b * ‖v‖ ^ 2) * B :=
      norm_integral_le_of_norm_le (hw.mul_const B).restrict hdom
    _ ≤ ∫ v : V, Real.exp (-b * ‖v‖ ^ 2) * B :=
      setIntegral_le_integral (hw.mul_const B)
        (Eventually.of_forall fun v => mul_nonneg (Real.exp_pos _).le hBn)
    _ = (Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) * B := by
      rw [integral_mul_const, integral_rexp_neg_mul_sq_norm hb]

end GaussianFourier
