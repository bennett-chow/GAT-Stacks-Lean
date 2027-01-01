/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.WeightedInterpolation

/-!
# Double Cauchy estimates for weighted moments

First, second and fourth moments control a weighted error, including zero moments.
The iterated estimate retains a genuinely varying family of slice measures. It
requires only the stated moment profiles and weighted-profile measurability.
-/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace MeasureTheory

/-- A small first moment and bounded second and fourth moments control a weighted
error by their exact product of square and fourth roots. -/
theorem integrable_mul_abs_and_integral_le_sqrt_product_moments
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f w : X → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hw4 : Integrable (fun x => w x ^ 4) μ) (hw : AEStronglyMeasurable w μ)
    (hf0 : ∀ x, 0 ≤ f x) :
    Integrable (fun x => f x * |w x|) μ ∧
      (∫ x, f x * |w x| ∂μ) ≤ Real.sqrt (∫ x, f x ∂μ) *
        Real.sqrt (Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, w x ^ 4 ∂μ)) := by
  have hfm : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf2
  have hww : Integrable (fun x => (w x ^ 2) ^ 2) μ := by
    simpa only [← pow_mul, Nat.reduceMul] using hw4
  have hwm : MemLp (fun x => w x ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (hw.pow 2)).mpr hww
  have hfw : Integrable (fun x => f x * w x ^ 2) μ := hfm.integrable_mul hwm
  have hfwabs : Integrable (fun x => f x * |w x| ^ 2) μ := by
    simpa only [sq_abs] using hfw
  obtain ⟨hi, hh⟩ := integrable_mul_and_integral_le_sqrt hf hfwabs hf0
    (fun x => abs_nonneg (w x))
  simp only [sq_abs] at hh
  have hroots (x : X) :
      Real.sqrt (f x ^ 2) * Real.sqrt (w x ^ 4) = f x * w x ^ 2 := by
    rw [show w x ^ 4 = (w x ^ 2) ^ 2 by ring, Real.sqrt_sq (hf0 x),
      Real.sqrt_sq (sq_nonneg (w x))]
  have hcs := integral_sqrt_mul_sqrt_le hf2 hw4 (fun x => sq_nonneg (f x))
    (fun x => pow_nonneg (sq_nonneg (w x)) 2 |>.trans_eq (by ring))
  simp only [hroots] at hcs
  exact ⟨hi, hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcs)
    (Real.sqrt_nonneg _))⟩

/-- The exact weighted-moment estimate for iterated integrals against arbitrary
slice measures. Weighted integrability follows from moment integrability and the
explicit measurability of its time profile; no product-measure assertion is made. -/
theorem integrable_iterated_mul_abs_and_integral_le_sqrt_product_moments
    {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {ν : Measure T} {μ : T → Measure X} {f w : T → X → ℝ}
    (hf : ∀ᵐ t ∂ν, Integrable (f t) (μ t))
    (hf2 : ∀ᵐ t ∂ν, Integrable (fun x => f t x ^ 2) (μ t))
    (hw4 : ∀ᵐ t ∂ν, Integrable (fun x => w t x ^ 4) (μ t))
    (hw : ∀ᵐ t ∂ν, AEStronglyMeasurable (w t) (μ t))
    (hf0 : ∀ᵐ t ∂ν, ∀ x, 0 ≤ f t x)
    (hfirst : Integrable (fun t => ∫ x, f t x ∂μ t) ν)
    (hsecond : Integrable (fun t => ∫ x, f t x ^ 2 ∂μ t) ν)
    (hfourth : Integrable (fun t => ∫ x, w t x ^ 4 ∂μ t) ν)
    (hweighted : AEStronglyMeasurable (fun t => ∫ x, f t x * |w t x| ∂μ t) ν) :
    (∀ᵐ t ∂ν, Integrable (fun x => f t x * |w t x|) (μ t)) ∧
    Integrable (fun t => ∫ x, f t x * |w t x| ∂μ t) ν ∧
      (∫ t, ∫ x, f t x * |w t x| ∂μ t ∂ν) ≤
        Real.sqrt (∫ t, ∫ x, f t x ∂μ t ∂ν) *
          Real.sqrt (Real.sqrt (∫ t, ∫ x, f t x ^ 2 ∂μ t ∂ν) *
            Real.sqrt (∫ t, ∫ x, w t x ^ 4 ∂μ t ∂ν)) := by
  let A := fun t => ∫ x, f t x ∂μ t
  let B := fun t => ∫ x, f t x ^ 2 ∂μ t
  let G := fun t => ∫ x, w t x ^ 4 ∂μ t
  let P := fun t => ∫ x, f t x * |w t x| ∂μ t
  let D := fun t => Real.sqrt (B t) * Real.sqrt (G t)
  let H := fun t => Real.sqrt (|A t|) * Real.sqrt (D t)
  have hB0 (t : T) : 0 ≤ B t := integral_nonneg (fun x => sq_nonneg (f t x))
  have hG0 (t : T) : 0 ≤ G t := integral_nonneg (fun x => by positivity)
  have hA0 : ∀ᵐ t ∂ν, 0 ≤ A t := hf0.mono (fun t ht => integral_nonneg ht)
  have hAabs : (∫ t, |A t| ∂ν) = ∫ t, A t ∂ν :=
    integral_congr_ae (hA0.mono (fun t ht => abs_of_nonneg ht))
  have hBm : MemLp (fun t => Real.sqrt (B t)) 2 ν := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hsecond.aestronglyMeasurable)).mpr
    change Integrable (fun t => Real.sqrt (B t) ^ 2) ν
    simpa only [Real.sq_sqrt (hB0 _)] using hsecond
  have hGm : MemLp (fun t => Real.sqrt (G t)) 2 ν := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hfourth.aestronglyMeasurable)).mpr
    change Integrable (fun t => Real.sqrt (G t) ^ 2) ν
    simpa only [Real.sq_sqrt (hG0 _)] using hfourth
  have hDi : Integrable D ν := hBm.integrable_mul hGm
  have hD0 (t : T) : 0 ≤ D t := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hDbound : (∫ t, D t ∂ν) ≤
      Real.sqrt (∫ t, B t ∂ν) * Real.sqrt (∫ t, G t ∂ν) :=
    integral_sqrt_mul_sqrt_le hsecond hfourth hB0 hG0
  have hAm : MemLp (fun t => Real.sqrt (|A t|)) 2 ν := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        hfirst.abs.aestronglyMeasurable)).mpr
    simpa only [Real.sq_sqrt (abs_nonneg _)] using hfirst.abs
  have hDm : MemLp (fun t => Real.sqrt (D t)) 2 ν := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hDi.aestronglyMeasurable)).mpr
    simpa only [Real.sq_sqrt (hD0 _)] using hDi
  have hHi : Integrable H ν := hAm.integrable_mul hDm
  have hHbound : (∫ t, H t ∂ν) ≤
      Real.sqrt (∫ t, A t ∂ν) * Real.sqrt (∫ t, D t ∂ν) := by
    have hh := integral_sqrt_mul_sqrt_le hfirst.abs hDi
      (fun t => abs_nonneg (A t)) hD0
    rw [hAabs] at hh
    exact hh
  have hslice : ∀ᵐ t ∂ν,
      Integrable (fun x => f t x * |w t x|) (μ t) ∧ P t ≤ H t := by
    filter_upwards [hf, hf2, hw4, hw, hf0] with t ht ht2 ht4 htw ht0
    obtain ⟨hi, hb⟩ := integrable_mul_abs_and_integral_le_sqrt_product_moments
      ht ht2 ht4 htw ht0
    refine ⟨hi, ?_⟩
    have ha : 0 ≤ A t := integral_nonneg ht0
    simpa only [H, D, abs_of_nonneg ha] using hb
  have hP0 : ∀ᵐ t ∂ν, 0 ≤ P t := by
    filter_upwards [hf0] with t ht
    exact integral_nonneg (fun x => mul_nonneg (ht x) (abs_nonneg _))
  have hPi : Integrable P ν := hHi.mono_nonneg hweighted hP0 (hslice.mono fun _ h => h.2)
  refine ⟨hslice.mono (fun _ h => h.1), hPi, ?_⟩
  calc
    (∫ t, P t ∂ν) ≤ ∫ t, H t ∂ν := integral_mono_ae hPi hHi (hslice.mono fun _ h => h.2)
    _ ≤ Real.sqrt (∫ t, A t ∂ν) * Real.sqrt (∫ t, D t ∂ν) := hHbound
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDbound) (Real.sqrt_nonneg _)

end MeasureTheory
