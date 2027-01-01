/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Parameter integration preserving a signed potential correction

Fubini is applied before the absolute value of the potential term.
Actual product integrability justifies every iterated integral; the
result retains cancellation in the parameter, rather than integrating
the pointwise absolute correction.
-/

noncomputable section
open MeasureTheory
namespace MeasureTheory
variable {P S : Type*} [MeasurableSpace P] [MeasurableSpace S]
  {ρ : Measure P} {μ : Measure S} [SFinite ρ] [SFinite μ]
/-- Integrate a signed potential correction in the parameter before taking its absolute value. -/
theorem abs_integral_transfer_le_after_parameter_integration
    {F Z G : P × S → ℝ} {φ : S → ℝ} {e : P → ℝ} {W : ℝ}
    (hF : Integrable F (ρ.prod μ)) (hZ : Integrable Z (ρ.prod μ))
    (hG : Integrable G (ρ.prod μ))
    (hφ : AEStronglyMeasurable φ μ) (hφW : ∀ x, |φ x| ≤ W)
    (he : Integrable e ρ)
    (herr : ∀ᵐ s ∂ρ, |(∫ x, F (s, x) ∂μ) - (∫ x, Z (s, x) ∂μ) +
      (∫ x, φ x * G (s, x) ∂μ)| ≤ e s) :
    |(∫ s, ∫ x, F (s, x) ∂μ ∂ρ) - (∫ s, ∫ x, Z (s, x) ∂μ ∂ρ)| ≤
      (∫ s, e s ∂ρ) + W * (∫ x, |∫ s, G (s, x) ∂ρ| ∂μ) := by
  have hPG : Integrable (fun z : P × S => φ z.2 * G z) (ρ.prod μ) :=
    hG.bdd_mul hφ.comp_snd (Filter.Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hφW z.2)
  have hFi := hF.integral_prod_left
  have hZi := hZ.integral_prod_left
  have hPi : Integrable (fun s => ∫ x, φ x * G (s, x) ∂μ) ρ := hPG.integral_prod_left
  have hsub : Integrable (fun s => (∫ x, F (s, x) ∂μ) - (∫ x, Z (s, x) ∂μ)) ρ := hFi.sub hZi
  have hsum : Integrable (fun s => (∫ x, F (s, x) ∂μ) - (∫ x, Z (s, x) ∂μ) +
      (∫ x, φ x * G (s, x) ∂μ)) ρ := (hFi.sub hZi).add hPi
  have herror : |(∫ s, ∫ x, F (s, x) ∂μ ∂ρ) -
      (∫ s, ∫ x, Z (s, x) ∂μ ∂ρ) + (∫ s, ∫ x, φ x * G (s, x) ∂μ ∂ρ)| ≤
      ∫ s, e s ∂ρ := by
    rw [← integral_sub hFi hZi, ← integral_add hsub hPi]
    exact abs_integral_le_integral_abs.trans (integral_mono_ae hsum.abs he herr)
  have hJ := hG.integral_prod_right
  have hφJ := hJ.bdd_mul hφ (Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hφW x)
  have hpot : |∫ s, ∫ x, φ x * G (s, x) ∂μ ∂ρ| ≤
      W * (∫ x, |∫ s, G (s, x) ∂ρ| ∂μ) := by
    rw [integral_integral_swap hPG]
    simp_rw [integral_const_mul]
    calc
      _ ≤ ∫ x, |φ x * (∫ s, G (s, x) ∂ρ)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, W * |∫ s, G (s, x) ∂ρ| ∂μ :=
        integral_mono hφJ.abs (hJ.abs.const_mul W) fun x => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hφW x) (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  have htri (a b : ℝ) : |a| ≤ |a + b| + |b| := by
    simpa only [add_sub_cancel_right] using abs_sub (a + b) b
  exact (htri _ _).trans (add_le_add herror hpot)
end MeasureTheory
