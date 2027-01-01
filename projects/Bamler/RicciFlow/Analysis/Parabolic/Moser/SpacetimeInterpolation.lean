/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.SliceInterpolation
import Mathlib.MeasureTheory.Integral.Prod

/-! # Actual space-time Sobolev gain from slice energy and a uniform mass bound -/
noncomputable section
open MeasureTheory Filter
namespace RicciFlow.Analysis.Parabolic
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  {τ : Measure T} {μ : Measure X} [SFinite μ]

/-- Slice Sobolev inequalities and a uniform square-mass bound imply the
space-time exponent gain, including product-measure integrability. No finite
ambient spatial volume is assumed. -/
theorem parabolic_spacetime_interpolation_of_sobolev
    {v : T → X → ℝ} {ν S A : ℝ} {E : T → ℝ}
    (hν : 2 < ν) (hS : 0 ≤ S)
    (hv : AEStronglyMeasurable (Function.uncurry v) (τ.prod μ))
    (hE : Integrable E τ) (hE0 : ∀ᵐ t ∂τ, 0 ≤ E t)
    (h2 : ∀ᵐ t ∂τ, Integrable (fun x => v t x ^ 2) μ)
    (hq : ∀ᵐ t ∂τ, Integrable (fun x => |v t x| ^ (2 * ν / (ν - 2))) μ)
    (hmass : ∀ᵐ t ∂τ, (∫ x, v t x ^ 2 ∂μ) ≤ A)
    (hsob : ∀ᵐ t ∂τ,
      (∫ x, |v t x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤ S * E t) :
    Integrable (fun p : T × X => |v p.1 p.2| ^ (2 + 4 / ν)) (τ.prod μ) ∧
      (∫ t, ∫ x, |v t x| ^ (2 + 4 / ν) ∂μ ∂τ) ≤
        S * A ^ (2 / ν) * ∫ t, E t ∂τ := by
  have hν0 : 0 < ν := by linarith
  have hexp : 0 ≤ 2 / ν := div_nonneg (by norm_num) hν0.le
  let f : T × X → ℝ := fun p => |v p.1 p.2| ^ (2 + 4 / ν)
  have hfm : AEStronglyMeasurable f (τ.prod μ) :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ 2 + 4 / ν)).comp continuous_abs)
      |>.comp_aestronglyMeasurable hv
  have hslice : ∀ᵐ t ∂τ, Integrable (fun x => f (t, x)) μ ∧
      (∫ x, f (t, x) ∂μ) ≤ S * A ^ (2 / ν) * E t := by
    filter_upwards [hv.prodMk_left, h2, hq, hmass, hsob, hE0] with t ht h2t hqt hmt hst hEt
    obtain ⟨hi, hb⟩ := parabolic_slice_interpolation_of_sobolev hν ht h2t hqt hst
    refine ⟨hi, hb.trans ?_⟩
    have hp := Real.rpow_le_rpow (integral_nonneg fun x => sq_nonneg (v t x)) hmt hexp
    calc
      _ ≤ S * E t * A ^ (2 / ν) := mul_le_mul_of_nonneg_left hp (mul_nonneg hS hEt)
      _ = _ := by ring
  have hbound : ∀ᵐ t ∂τ, ‖∫ x, f (t, x) ∂μ‖ ≤ S * A ^ (2 / ν) * E t := by
    filter_upwards [hslice] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)]
    exact ht.2
  have hfi : Integrable (fun t => ∫ x, f (t, x) ∂μ) τ :=
    (hE.const_mul (S * A ^ (2 / ν))).mono' hfm.integral_prod_right' hbound
  have hnorm : Integrable (fun t => ∫ x, ‖f (t, x)‖ ∂μ) τ := by
    simpa only [f, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hfi
  refine ⟨(integrable_prod_iff hfm).2 ⟨hslice.mono fun _ h => h.1, hnorm⟩, ?_⟩
  calc
    _ ≤ ∫ t, S * A ^ (2 / ν) * E t ∂τ :=
      integral_mono_ae hfi (hE.const_mul _) (hslice.mono fun _ h => h.2)
    _ = _ := integral_const_mul _ _

end RicciFlow.Analysis.Parabolic
