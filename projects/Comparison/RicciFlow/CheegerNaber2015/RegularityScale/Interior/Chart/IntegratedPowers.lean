/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Subquadratic moments from finitely many scalar energy estimates -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace DifferentialGeometry

def finiteEnergyMomentBound (d : ℕ) (A B P : ℝ) :=
  1 + 2 * A ^ 2 + (2 * B ^ 2 * d) * ((d : ℝ) * P)

theorem integral_rpow_le_of_finite_sqrt_energy {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} {h : ι → X → ℝ} {A B P q : ℝ}
    (hq : 0 ≤ q) (hq2 : q ≤ 2)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hh0 : ∀ i, ∀ᵐ x ∂μ, 0 ≤ h i x)
    (hf : ∀ᵐ x ∂μ, f x ≤ A + B * ∑ i, Real.sqrt (h i x))
    (hint : Integrable (fun x => f x ^ q) μ) (hInt : ∀ i, Integrable (h i) μ)
    (hE : ∀ i, ∫ x, h i x ∂μ ≤ P * μ.real univ) :
    ∫ x, f x ^ q ∂μ ≤ finiteEnergyMomentBound (Fintype.card ι) A B P * μ.real univ := by
  classical
  let d : ℝ := Fintype.card ι
  let C := 2 * B ^ 2 * d
  have hC : 0 ≤ C := mul_nonneg (by positivity) (Nat.cast_nonneg _)
  have hb : ∀ᵐ x ∂μ, f x ^ q ≤ (1 + 2 * A ^ 2) + C * ∑ i, h i x := by
    filter_upwards [hf0, hf, ae_all_iff.mpr hh0] with x hx hf' hx'
    let S := ∑ i, Real.sqrt (h i x)
    have hsq : S ^ 2 ≤ d * ∑ i, h i x := by
      have hh := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => Real.sqrt (h i x))
      simpa only [Real.sq_sqrt (hx' _), Finset.card_univ] using hh
    have hfx : f x ^ q ≤ 1 + f x ^ 2 := by
      by_cases h1 : f x ≤ 1
      · exact (Real.rpow_le_one hx h1 hq).trans (by nlinarith [sq_nonneg (f x)])
      · have hp := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hq2
        rw [Real.rpow_two] at hp
        linarith
    have hs := pow_le_pow_left₀ hx hf' 2
    change f x ^ 2 ≤ (A + B * S) ^ 2 at hs
    have hu := mul_le_mul_of_nonneg_left hsq (sq_nonneg B)
    change _ ≤ (1 + 2 * A ^ 2) + (2 * B ^ 2 * d) * ∑ i, h i x
    nlinarith [sq_nonneg (A - B * S)]
  have hI := integrable_finsetSum Finset.univ (fun i _ => hInt i)
  have hh := integral_mono_ae hint ((integrable_const (1 + 2 * A ^ 2)).add (hI.const_mul C)) hb
  apply hh.trans
  change (∫ x, ((1 + 2 * A ^ 2) + C * ∑ i, h i x) ∂μ) ≤ _
  rw [integral_add (integrable_const _) (hI.const_mul C), integral_const, integral_const_mul,
    integral_finsetSum _ (fun i _ => hInt i)]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hE i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  change μ.real univ • (1 + 2 * A ^ 2) + C * (∑ i, ∫ x, h i x ∂μ) ≤ _
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hC)).trans_eq
  dsimp only [finiteEnergyMomentBound, C, d, smul_eq_mul]
  ring

end DifferentialGeometry
