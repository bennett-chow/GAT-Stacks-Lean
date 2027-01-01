/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# An L1 estimate from two integrable energies

Pointwise squared control by the product of two nonnegative integrable
energies yields actual integrability and the sharp Cauchy--Schwarz bound.
The measure is arbitrary and need not be finite.
-/

noncomputable section
open MeasureTheory Filter
namespace MeasureTheory
/-- Two integrable nonnegative energies control an L1 quantity by Cauchy--Schwarz. -/
theorem integrable_and_integral_abs_le_sqrt_mul_of_sq_le
    {S : Type*} [MeasurableSpace S] {μ : Measure S} {f e h : S → ℝ}
    (hf : AEStronglyMeasurable f μ) (he : Integrable e μ) (hh : Integrable h μ)
    (he0 : ∀ᵐ x ∂μ, 0 ≤ e x) (hh0 : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hb : ∀ᵐ x ∂μ, f x ^ 2 ≤ e x * h x) :
    Integrable f μ ∧ (∫ x, |f x| ∂μ) ≤
      Real.sqrt (∫ x, e x ∂μ) * Real.sqrt (∫ x, h x ∂μ) := by
  have hse : AEStronglyMeasurable (fun x => Real.sqrt (e x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable he.aestronglyMeasurable
  have hsh : AEStronglyMeasurable (fun x => Real.sqrt (h x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hh.aestronglyMeasurable
  have hse2 : MemLp (fun x => Real.sqrt (e x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq hse).2
    exact he.congr (he0.mono fun x hx => (Real.sq_sqrt hx).symm)
  have hsh2 : MemLp (fun x => Real.sqrt (h x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq hsh).2
    exact hh.congr (hh0.mono fun x hx => (Real.sq_sqrt hx).symm)
  have hip : Integrable (fun x => Real.sqrt (e x) * Real.sqrt (h x)) μ :=
    hse2.integrable_mul hsh2
  have hbound : ∀ᵐ x ∂μ, |f x| ≤ Real.sqrt (e x) * Real.sqrt (h x) := by
    filter_upwards [he0, hh0, hb] with x hex hhx hbx
    have hs : (Real.sqrt (e x) * Real.sqrt (h x)) ^ 2 = e x * h x := by
      rw [mul_pow, Real.sq_sqrt hex, Real.sq_sqrt hhx]
    have hp := mul_nonneg (Real.sqrt_nonneg (e x)) (Real.sqrt_nonneg (h x))
    nlinarith [sq_abs (f x), abs_nonneg (f x)]
  have hi := hip.mono' hf (by simpa only [Real.norm_eq_abs] using hbound)
  refine ⟨hi, ?_⟩
  have hpq : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hhld := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (e x))
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (h x))
    (by simpa using hse2) (by simpa using hsh2)
  have hIe : (∫ x, (Real.sqrt (e x)) ^ (2 : ℝ) ∂μ) = ∫ x, e x ∂μ := by
    apply integral_congr_ae
    filter_upwards [he0] with x hx
    rw [Real.rpow_two, Real.sq_sqrt hx]
  have hIh : (∫ x, (Real.sqrt (h x)) ^ (2 : ℝ) ∂μ) = ∫ x, h x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hh0] with x hx
    rw [Real.rpow_two, Real.sq_sqrt hx]
  rw [hIe, hIh, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hhld
  exact (integral_mono_ae hi.norm hip hbound).trans hhld
end MeasureTheory

