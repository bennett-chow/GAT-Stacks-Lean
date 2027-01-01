/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A sharp difference bound for averages on nested finite-measure sets. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal ProbabilityTheory
namespace ProbabilityTheory

/-- If `0 ≤ f ≤ K`, changing from the conditional mean on `B` to that on a
positive-measure subset `A` changes the mean by at most `K` times the relative
mass lost.  Both conditional means use the same underlying measure. -/
theorem abs_integral_cond_sub_le_of_nonneg_bounded
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (hA0 : μ A ≠ 0) (hBfin : μ B ≠ ∞) {f : X → ℝ} {K : ℝ}
    (hf : IntegrableOn f B μ) (hlo : ∀ x ∈ B, 0 ≤ f x) (hhi : ∀ x ∈ B, f x ≤ K) :
    |(∫ x, f x ∂μ[|A]) - ∫ x, f x ∂μ[|B]| ≤ K * (1 - μ.real A / μ.real B) := by
  have hAfin := measure_ne_top_of_subset hAB hBfin
  have hB0 : μ B ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (pos_iff_ne_zero.mpr hA0) (measure_mono hAB))
  have ha : 0 < μ.real A := ENNReal.toReal_pos hA0 hAfin
  have hb : 0 < μ.real B := ENNReal.toReal_pos hB0 hBfin
  have hab : μ.real A ≤ μ.real B := measureReal_mono hAB hBfin
  let : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure_of_finite hA0 hAfin
  let : IsProbabilityMeasure μ[|B] := cond_isProbabilityMeasure_of_finite hB0 hBfin
  let a := ∫ x, f x ∂μ[|A]
  let b := ∫ x, f x ∂μ[|B]
  let J := ∫ x in B \ A, f x ∂μ[|B]
  let p := μ.real A / μ.real B
  have hfa : Integrable f μ[|A] :=
    (hf.mono_set hAB).smul_measure (ENNReal.inv_ne_top.mpr hA0)
  have hfb : Integrable f μ[|B] := hf.smul_measure (ENNReal.inv_ne_top.mpr hB0)
  have ha0 : 0 ≤ a := integral_nonneg_of_ae
    (ae_cond_of_forall_mem hA (fun x hx => hlo x (hAB hx)))
  have haK : a ≤ K := by
    have hi := integral_mono_ae hfa (integrable_const K)
      (ae_cond_of_forall_mem hA (fun x hx => hhi x (hAB hx)))
    simpa only [integral_const, probReal_univ, one_smul] using hi
  have hp1 : p ≤ 1 := (div_le_one hb).mpr hab
  have hmassA : μ[|B].real A = p := by
    dsimp only [Measure.real, p]
    rw [cond_apply hB, inter_eq_right.mpr hAB, ENNReal.toReal_mul, ENNReal.toReal_inv]
    ring
  have hmassB : μ[|B].real B = 1 := by
    dsimp only [Measure.real]
    rw [cond_apply_self hB0 hBfin, ENNReal.toReal_one]
  have hmassDiff : μ[|B].real (B \ A) = 1 - p := by
    rw [measureReal_sdiff hAB hA, hmassA, hmassB]
  have hJ0 : 0 ≤ J := integral_nonneg_of_ae
    ((ae_restrict_mem (hB.diff hA)).mono fun x hx => hlo x hx.1)
  have hJK : J ≤ K * (1 - p) := by
    have hi := integral_mono_ae hfb.integrableOn (integrable_const K)
      ((ae_restrict_mem (hB.diff hA)).mono fun x hx => hhi x hx.1)
    have he : (∫ _x in B \ A, K ∂μ[|B]) = K * (1 - p) := by
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
      change (μ[|B]).real (B \ A) * K = _
      rw [hmassDiff, mul_comm]
    exact hi.trans_eq he
  have hJ : J = b - p * a := by
    dsimp only [J, a, b, p]
    simp only [cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      Measure.restrict_smul, Measure.restrict_restrict_of_subset sdiff_subset]
    rw [setIntegral_sdiff hA hf hAB]
    dsimp only [Measure.real] at ha hb ⊢
    field_simp
  have hterm0 : 0 ≤ (1 - p) * a := mul_nonneg (sub_nonneg.mpr hp1) ha0
  have htermK : (1 - p) * a ≤ K * (1 - p) := by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left haK (sub_nonneg.mpr hp1)
  change |a - b| ≤ K * (1 - p)
  apply abs_le.mpr
  constructor <;> nlinarith only [hJ, hJ0, hJK, hterm0, htermK]

end ProbabilityTheory
