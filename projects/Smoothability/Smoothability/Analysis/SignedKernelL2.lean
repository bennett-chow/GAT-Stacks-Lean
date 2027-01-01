/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
A signed-kernel ingredient for first-order Friedrichs commutators.  All
majorants below control the actual integrand before integration.  No weak
partial derivative, elliptic regularity, or desired L2 operator bound is an input.
-/
public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Smoothability.SignedKernelL2

section Weighted
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- Weighted Cauchy--Schwarz, allowing extended nonnegative kernels. -/
theorem weighted_lintegral_sq_le {k v : Y → ℝ≥0∞}
    (hk : AEMeasurable k ν) (hv : AEMeasurable v ν) :
    (∫⁻ y, k y * v y ∂ν) ^ 2 ≤
      (∫⁻ y, k y ∂ν) * (∫⁻ y, k y * v y ^ 2 ∂ν) := by
  have hg : AEMeasurable (fun y => k y * v y ^ (2 : ℕ)) ν := hk.mul (hv.pow_const 2)
  have h := ENNReal.lintegral_mul_norm_pow_le hk hg
    (p := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have heq (a b : ℝ≥0∞) :
      a ^ (1 / 2 : ℝ) * (a * b ^ 2) ^ (1 / 2 : ℝ) = a * b := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  simp_rw [heq] at h
  have hs := pow_le_pow_left' h 2
  simpa only [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one] using hs
end Weighted

section Schur
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The column estimate is the Tonelli step of the Schur test. -/
theorem lintegral_weighted_sq_le {k : X × Y → ℝ≥0∞} {v : Y → ℝ≥0∞}
    (hk : Measurable k) (hv : AEMeasurable v ν) (B : ℝ≥0)
    (hcol : ∀ y, ∫⁻ x, k (x, y) ∂μ ≤ B) :
    (∫⁻ x, ∫⁻ y, k (x, y) * v y ^ 2 ∂ν ∂μ) ≤ B * ∫⁻ y, v y ^ 2 ∂ν := by
  rw [lintegral_lintegral_swap (hk.aemeasurable.mul (hv.comp_snd.pow_const 2))]
  calc
    (∫⁻ y, ∫⁻ x, k (x, y) * v y ^ 2 ∂μ ∂ν) =
        ∫⁻ y, (∫⁻ x, k (x, y) ∂μ) * v y ^ 2 ∂ν := by
      apply lintegral_congr
      intro y
      exact lintegral_mul_const _ (hk.comp measurable_prodMk_right)
    _ ≤ ∫⁻ y, B * v y ^ 2 ∂ν :=
      lintegral_mono fun y => mul_le_mul' (hcol y) le_rfl
    _ = B * ∫⁻ y, v y ^ 2 ∂ν := lintegral_const_mul' _ _ ENNReal.coe_ne_top

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W]

/-- A genuine signed/vector kernel estimate. The sole size hypothesis bounds
its actual integrand pointwise by a nonnegative kernel times the input norm. -/
theorem schur_integral_sq_le {F : X × Y → V} {k : X × Y → ℝ≥0∞} {u : Y → W}
    (hk : Measurable k) (hu : AEStronglyMeasurable u ν) (A B : ℝ≥0)
    (hrow : ∀ x, ∫⁻ y, k (x, y) ∂ν ≤ A)
    (hcol : ∀ y, ∫⁻ x, k (x, y) ∂μ ≤ B)
    (hdom : ∀ x y, ‖F (x, y)‖ₑ ≤ k (x, y) * ‖u y‖ₑ) :
    (∫⁻ x, ‖∫ y, F (x, y) ∂ν‖ₑ ^ 2 ∂μ) ≤
      (A : ℝ≥0∞) * B * ∫⁻ y, ‖u y‖ₑ ^ 2 ∂ν := by
  have hp (x : X) : ‖∫ y, F (x, y) ∂ν‖ₑ ^ 2 ≤
      A * ∫⁻ y, k (x, y) * ‖u y‖ₑ ^ 2 ∂ν := by
    have hn := (enorm_integral_le_lintegral_enorm (μ := ν) (fun y => F (x, y))).trans
      (lintegral_mono (hdom x))
    calc
      ‖∫ y, F (x, y) ∂ν‖ₑ ^ 2 ≤ (∫⁻ y, k (x, y) * ‖u y‖ₑ ∂ν) ^ 2 :=
        pow_le_pow_left' hn 2
      _ ≤ (∫⁻ y, k (x, y) ∂ν) * ∫⁻ y, k (x, y) * ‖u y‖ₑ ^ 2 ∂ν :=
        weighted_lintegral_sq_le (hk.comp measurable_prodMk_left).aemeasurable hu.enorm
      _ ≤ A * ∫⁻ y, k (x, y) * ‖u y‖ₑ ^ 2 ∂ν :=
        mul_le_mul' (hrow x) le_rfl
  calc
    (∫⁻ x, ‖∫ y, F (x, y) ∂ν‖ₑ ^ 2 ∂μ) ≤
        ∫⁻ x, A * ∫⁻ y, k (x, y) * ‖u y‖ₑ ^ 2 ∂ν ∂μ := lintegral_mono hp
    _ = A * ∫⁻ x, ∫⁻ y, k (x, y) * ‖u y‖ₑ ^ 2 ∂ν ∂μ :=
      lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ A * (B * ∫⁻ y, ‖u y‖ₑ ^ 2 ∂ν) :=
      mul_le_mul' le_rfl (lintegral_weighted_sq_le hk hu.enorm B hcol)
    _ = _ := (mul_assoc _ _ _).symm

/-- Schur's test gives actual L2 membership and its squared norm estimate.
The integral's measurability comes from the actual jointly measurable kernel. -/
theorem schur_memLp_and_sq_bound {F : X × Y → V} {k : X × Y → ℝ≥0∞} {u : Y → W}
    (hF : AEStronglyMeasurable F (μ.prod ν)) (hk : Measurable k)
    (hu : MemLp u 2 ν) (A B : ℝ≥0)
    (hrow : ∀ x, ∫⁻ y, k (x, y) ∂ν ≤ A)
    (hcol : ∀ y, ∫⁻ x, k (x, y) ∂μ ≤ B)
    (hdom : ∀ x y, ‖F (x, y)‖ₑ ≤ k (x, y) * ‖u y‖ₑ) :
    MemLp (fun x => ∫ y, F (x, y) ∂ν) 2 μ ∧
    eLpNorm (fun x => ∫ y, F (x, y) ∂ν) 2 μ ^ 2 ≤
      (A : ℝ≥0∞) * B * eLpNorm u 2 ν ^ 2 := by
  have hm := hF.integral_prod_right'
  have hs := schur_integral_sq_le hk hu.aestronglyMeasurable A B hrow hcol hdom
  have hu2 : eLpNorm u 2 ν ^ (2 : ℕ) = ∫⁻ y, ‖u y‖ₑ ^ (2 : ℕ) ∂ν := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hu.aestronglyMeasurable
  have hf2 : eLpNorm (fun x => ∫ y, F (x, y) ∂ν) 2 μ ^ (2 : ℕ) =
      ∫⁻ x, ‖∫ y, F (x, y) ∂ν‖ₑ ^ (2 : ℕ) ∂μ := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hm
  rw [← hu2, ← hf2] at hs
  refine ⟨?_, hs⟩
  rw [memLp_iff]
  have hfin : (A : ℝ≥0∞) * B * eLpNorm u 2 ν ^ (2 : ℕ) < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
      (WithTop.pow_lt_top hu.eLpNorm_lt_top)
  have hout := hs.trans_lt hfin
  exact ((WithTop.pow_lt_top_iff).mp hout).resolve_right (by norm_num)

omit [NormedSpace ℝ V] in
/-- The same hypotheses give integrability of the actual vector integrand on
almost every row. Together with completeness of the target in applications,
this rules out the default-zero conventions of the Bochner integral. -/
theorem schur_ae_integrable {F : X × Y → V} {k : X × Y → ℝ≥0∞} {u : Y → W}
    (hF : AEStronglyMeasurable F (μ.prod ν)) (hk : Measurable k)
    (hu : MemLp u 2 ν) (A B : ℝ≥0)
    (hrow : ∀ x, ∫⁻ y, k (x, y) ∂ν ≤ A)
    (hcol : ∀ y, ∫⁻ x, k (x, y) ∂μ ≤ B)
    (hdom : ∀ x y, ‖F (x, y)‖ₑ ≤ k (x, y) * ‖u y‖ₑ) :
    ∀ᵐ x ∂μ, Integrable (fun y => F (x, y)) ν := by
  have hu2 : (∫⁻ y, ‖u y‖ₑ ^ (2 : ℕ) ∂ν) < ∞ := by
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        hu.eLpNorm_lt_top
  have htotal := (lintegral_weighted_sq_le hk hu.aestronglyMeasurable.enorm B hcol).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hu2)
  have hwm : AEMeasurable (fun x => ∫⁻ y, k (x, y) * ‖u y‖ₑ ^ (2 : ℕ) ∂ν) μ :=
    (hk.aemeasurable.mul (hu.aestronglyMeasurable.enorm.comp_snd.pow_const 2)).lintegral_prod_right'
  filter_upwards [hF.prodMk_left, ae_lt_top' hwm htotal.ne] with x hx hwx
  refine ⟨hx, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hw := weighted_lintegral_sq_le (k := fun y => k (x, y))
    (hk.comp measurable_prodMk_left).aemeasurable hu.aestronglyMeasurable.enorm
  have hs : (∫⁻ y, k (x, y) * ‖u y‖ₑ ∂ν) ^ (2 : ℕ) < ∞ :=
    hw.trans_lt (ENNReal.mul_lt_top ((hrow x).trans_lt ENNReal.coe_lt_top) hwx)
  exact (lintegral_mono (hdom x)).trans_lt
    (((WithTop.pow_lt_top_iff).mp hs).resolve_right (by norm_num))

end Schur
end Smoothability.SignedKernelL2
