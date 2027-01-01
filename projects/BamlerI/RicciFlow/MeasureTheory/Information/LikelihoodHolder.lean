/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.RealDensity
import Mathlib.MeasureTheory.Integral.MeanInequalities
/-!
# Extended Holder transfer from actual likelihood moments

Arbitrary nonnegative extended tests are covered. A finite reference power
integral supplies ordinary integrability in the transferred measure.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
/-- Extended Hölder transfer from actual likelihood moments, including unbounded tests. -/
theorem lintegral_withDensity_le_of_moments {ρ : X → ℝ} {A p : ℝ}
    (hρ : AEMeasurable ρ μ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hm : ∀ q : ℝ, 1 < q → Integrable (fun y => (ρ y) ^ q) μ ∧
      (∫ y, (ρ y) ^ q ∂μ) ≤ Real.exp (A * q * (q-1)))
    (hp : 1 < p) {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ y, f y ∂μ.withDensity (fun y => ENNReal.ofReal (ρ y))) ≤
      ENNReal.ofReal (Real.exp (A/(p-1))) * (∫⁻ y, (f y) ^ p ∂μ) ^ (1/p) := by
  let q := p/(p-1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hpq.symm.lt
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hd : (∫⁻ y, (ENNReal.ofReal (ρ y)) ^ q ∂μ) ≤
      ENNReal.ofReal (Real.exp (A * q * (q-1))) := by
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (hρ0 _) hq0.le]
    rw [← ofReal_integral_eq_lintegral_ofReal (hm q hq).1
      (ae_of_all _ (fun y => Real.rpow_nonneg (hρ0 y) q))]
    exact ENNReal.ofReal_le_ofReal (hm q hq).2
  have hroot := ENNReal.rpow_le_rpow hd (by positivity : 0 ≤ 1/q)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity : 0 ≤ 1/q)] at hroot
  have hc : (Real.exp (A * q * (q-1))) ^ (1/q) = Real.exp (A/(p-1)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    dsimp [q]
    field_simp [(zero_lt_one.trans hp).ne', (sub_pos.mpr hp).ne']
    ring
  rw [hc] at hroot
  rw [lintegral_withDensity_eq_lintegral_mul₀ hρ.ennreal_ofReal hf]
  calc
    (∫⁻ y, ((fun z => ENNReal.ofReal (ρ z)) * f) y ∂μ) =
        ∫⁻ y, (f * (fun z => ENNReal.ofReal (ρ z))) y ∂μ := by
      simp only [Pi.mul_apply,mul_comm]
    _ ≤ (∫⁻ y, (f y) ^ p ∂μ) ^ (1/p) *
        (∫⁻ y, (ENNReal.ofReal (ρ y)) ^ q ∂μ) ^ (1/q) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf hρ.ennreal_ofReal
    _ ≤ (∫⁻ y, (f y) ^ p ∂μ) ^ (1/p) * ENNReal.ofReal (Real.exp (A/(p-1))) :=
      mul_le_mul_right hroot _
    _ = _ := mul_comm _ _

/-- Finite reference power integral supplies ordinary integrability after transfer. -/
theorem integrable_withDensity_and_integral_le_of_moments {ρ f : X → ℝ} {A p : ℝ}
    (hρ : AEMeasurable ρ μ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hm : ∀ q : ℝ, 1 < q → Integrable (fun y => (ρ y) ^ q) μ ∧
      (∫ y, (ρ y) ^ q ∂μ) ≤ Real.exp (A * q * (q-1)))
    (hp : 1 < p) (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hfinite : (∫⁻ y, ENNReal.ofReal ((f y) ^ p) ∂μ) < (⊤ : ENNReal)) :
    Integrable f (μ.withDensity (fun y => ENNReal.ofReal (ρ y))) ∧
      (∫ y, f y ∂μ.withDensity (fun y => ENNReal.ofReal (ρ y))) ≤
        Real.exp (A/(p-1)) * (∫ y, (f y) ^ p ∂μ) ^ (1/p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpower : Integrable (fun y => (f y) ^ p) μ :=
    ⟨(hf.pow_const p).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun y => Real.rpow_nonneg (hf0 y) p))).mpr
        hfinite⟩
  have hh := lintegral_withDensity_le_of_moments hρ hρ0 hm hp hf.ennreal_ofReal.aemeasurable
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (hf0 _) hp0.le] at hh
  have hright : ENNReal.ofReal (Real.exp (A/(p-1))) *
      (∫⁻ y, ENNReal.ofReal ((f y) ^ p) ∂μ) ^ (1/p) < (⊤ : ENNReal) := by
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfinite.ne)
  have hint : Integrable f (μ.withDensity (fun y => ENNReal.ofReal (ρ y))) :=
    ⟨hf.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).mpr (hh.trans_lt hright)⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf0),
    ← ofReal_integral_eq_lintegral_ofReal hpower
      (ae_of_all _ (fun y => Real.rpow_nonneg (hf0 y) p))] at hh
  rw [ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg (fun y => Real.rpow_nonneg (hf0 y) p)) (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg (integral_nonneg (fun y => Real.rpow_nonneg (hf0 y) p)) _))).mp hh
end MeasureTheory
