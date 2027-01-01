/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PartitionODE
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The scalar remainder in the partition identity

Source: `VolumeDichotomy02.tex`, paragraph following `eq:LWmoment`.
The positive lower scalar bound and subcritical weight bound imply the required
pointwise domination. A Gaussian scalar moment then bounds the actual remainder.
-/

noncomputable section
open MeasureTheory
namespace RicciFlow.VolumeDichotomy

/-- The lower scalar bound converts the subcritical weight into the Li–Wang
moment density, with one constant uniform over all points. -/
theorem scalar_weight_le_moment {X : Type*} (S F : X → ℝ)
    {p c C m ε : ℝ} (hw : WeightBounds S F p c C)
    (hm : 0 < m) (hlower : ∀ x, m ≤ S x) (hεp : ε < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, S x * F x ≤ K * S x ^ (2 - ε) := by
  let K := C * (m ^ (ε - 1) + m ^ (ε - p))
  refine ⟨K, mul_pos hw.C_pos (add_pos (Real.rpow_pos_of_pos hm _)
    (Real.rpow_pos_of_pos hm _)), ?_⟩
  intro x
  have hS : 0 < S x := hm.trans_le (hlower x)
  have hq : 0 ≤ S x ^ (2 - ε) := Real.rpow_nonneg hS.le _
  have h₁ : S x = S x ^ (ε - 1) * S x ^ (2 - ε) := by
    rw [← Real.rpow_add hS]
    convert (Real.rpow_one (S x)).symm using 1
    congr 1
    ring
  have h₂ : S x * S x ^ (1 - p) = S x ^ (ε - p) * S x ^ (2 - ε) := by
    calc
      S x * S x ^ (1 - p) = S x ^ (1 : ℝ) * S x ^ (1 - p) := by
        rw [Real.rpow_one]
      _ = S x ^ (ε - p) * S x ^ (2 - ε) := by
        rw [← Real.rpow_add hS, ← Real.rpow_add hS]
        congr 1
        ring
  have hb₁ := Real.rpow_le_rpow_of_nonpos hm (hlower x)
    (show ε - 1 ≤ 0 by linarith [hw.p_lt_one])
  have hb₂ := Real.rpow_le_rpow_of_nonpos hm (hlower x)
    (show ε - p ≤ 0 by linarith)
  have hupper := mul_le_mul_of_nonneg_left (hw.upper x) hS.le
  have h₁' := mul_le_mul_of_nonneg_right hb₁ hq
  have h₂' := mul_le_mul_of_nonneg_right hb₂ hq
  rw [← h₁] at h₁'
  rw [← h₂] at h₂'
  dsimp [K]
  nlinarith [hw.C_pos]

/-- Transport a scalar moment on a measurable region (in particular a potential
sublevel) to `SF`, proving its integrability as well as its integral bound. -/
theorem scalar_weight_integral_le_moment
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (S F : X → ℝ)
    (s : Set X) {K B ε : ℝ} (hK : 0 ≤ K)
    (hS : ∀ x, 0 ≤ S x) (hF : ∀ x, 0 ≤ F x)
    (hdom : ∀ x, S x * F x ≤ K * S x ^ (2 - ε))
    (hmeas : AEStronglyMeasurable (fun x => S x * F x) (μ.restrict s))
    (hqi : IntegrableOn (fun x => S x ^ (2 - ε)) s μ)
    (hbound : (∫ x in s, S x ^ (2 - ε) ∂μ) ≤ B) :
    IntegrableOn (fun x => S x * F x) s μ ∧
      (∫ x in s, S x * F x ∂μ) ≤ K * B := by
  have hi : Integrable (fun x => S x * F x) (μ.restrict s) :=
    (hqi.const_mul K).mono_nonneg hmeas
      (Filter.Eventually.of_forall (fun x => mul_nonneg (hS x) (hF x)))
      (Filter.Eventually.of_forall hdom)
  refine ⟨hi, ?_⟩
  calc
    (∫ x in s, S x * F x ∂μ) ≤ ∫ x in s, K * S x ^ (2 - ε) ∂μ :=
      integral_mono hi (hqi.const_mul K) hdom
    _ = K * ∫ x in s, S x ^ (2 - ε) ∂μ := integral_const_mul _ _
    _ ≤ K * B := mul_le_mul_of_nonneg_left hbound hK

/-- Discarding the two nonpositive terms in the scalar remainder gives the
factor `2/T` times the weighted scalar integral. -/
theorem partitionScalarError_le_scalar_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f S F : X → ℝ)
    {T : ℝ} (hT : 0 < T) (hS : ∀ x, 0 ≤ S x) (hF : ∀ x, 0 ≤ F x)
    (hFi : Integrable (fun x => F x * gaussianWeight f T x) μ)
    (hSFi : Integrable (fun x => S x * F x * gaussianWeight f T x) μ) :
    partitionScalarError μ f S F T ≤
      (2 / T) * ∫ x, S x * F x * gaussianWeight f T x ∂μ := by
  have hErr : Integrable (fun x =>
      (((2 * S x - 1) * T⁻¹ - T⁻¹ ^ 2 * S x) * F x) *
        gaussianWeight f T x) μ := by
    convert (hSFi.const_mul (2 * T⁻¹ - T⁻¹ ^ 2)).sub (hFi.const_mul T⁻¹) using 1
    ext x
    dsimp
    ring
  rw [partitionScalarError, ← integral_const_mul]
  apply integral_mono hErr (hSFi.const_mul (2 / T))
  intro x
  have hw : 0 ≤ gaussianWeight f T x := (Real.exp_pos _).le
  have hFw : 0 ≤ F x * gaussianWeight f T x := mul_nonneg (hF x) hw
  have hSFw : 0 ≤ S x * F x * gaussianWeight f T x :=
    mul_nonneg (mul_nonneg (hS x) (hF x)) hw
  have hneg₁ := mul_nonneg (inv_nonneg.mpr hT.le) hFw
  have hneg₂ := mul_nonneg (sq_nonneg T⁻¹) hSFw
  dsimp only
  rw [div_eq_mul_inv]
  nlinarith

/-- A Gaussian `(2-ε)` scalar moment gives the scalar error `O(T^ε)`.
All integrability clauses are explicit, so the Bochner integral's default value
cannot act as a substitute for the analytic hypotheses. -/
theorem partitionScalarError_le_of_gaussian_moment
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f S F : X → ℝ)
    {T K C ε : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (hS : ∀ x, 0 ≤ S x) (hF : ∀ x, 0 ≤ F x)
    (hdom : ∀ x, S x * F x ≤ K * S x ^ (2 - ε))
    (hFi : Integrable (fun x => F x * gaussianWeight f T x) μ)
    (hSFi : Integrable (fun x => S x * F x * gaussianWeight f T x) μ)
    (hqi : Integrable (fun x => S x ^ (2 - ε) * gaussianWeight f T x) μ)
    (hmoment : (∫ x, S x ^ (2 - ε) * gaussianWeight f T x ∂μ) ≤
      C * T ^ (1 + ε)) :
    partitionScalarError μ f S F T ≤ (2 * K * C) * T ^ ε := by
  have hweighted : (∫ x, S x * F x * gaussianWeight f T x ∂μ) ≤
      K * ∫ x, S x ^ (2 - ε) * gaussianWeight f T x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hSFi (hqi.const_mul K)
    intro x
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hdom x)
      (show 0 ≤ gaussianWeight f T x from (Real.exp_pos _).le)
  have hbound := (partitionScalarError_le_scalar_integral μ f S F hT hS hF hFi hSFi).trans
    (mul_le_mul_of_nonneg_left (hweighted.trans
      (mul_le_mul_of_nonneg_left hmoment hK)) (by positivity : 0 ≤ 2 / T))
  have hpower : T ^ (1 + ε) = T * T ^ ε := by
    rw [Real.rpow_add hT, Real.rpow_one]
  rw [hpower] at hbound
  convert hbound using 1
  field_simp

end RicciFlow.VolumeDichotomy
