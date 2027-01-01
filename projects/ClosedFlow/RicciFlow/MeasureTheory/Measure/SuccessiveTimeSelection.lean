/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Time selection before successive scalar coarea

Only the macroscopic spatial energy is integrated in time. Fubini applies to
the ordinary measurable projected bad set. No fiber-energy function of time
or of both slicing values occurs in this statement.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace RicciFlow.MeasureTheory

/-- On a unit time interval, bounded macroscopic energy and a projected bad
set of mass less than one half yield a time with spatial bad-image mass less
than one and energy less than `2 (C+1)`. The latter bound is uniform in the row. -/
theorem exists_time_with_small_bad_section_and_energy
    {B : Set (ℝ × (ℝ × ℝ))} (hB : MeasurableSet B)
    (hsmall : volume.prod (volume.prod volume) B < 1 / 2)
    {T : ℝ} {E : ℝ → ℝ≥0∞}
    (hE : AEMeasurable E (volume.restrict (Ioo (T - 2) (T - 1))))
    {C : ℝ≥0} (henergy : ∫⁻ t in Ioo (T - 2) (T - 1), E t ≤ C) :
    ∃ t ∈ Ioo (T - 2) (T - 1),
      (volume.prod volume) (Prod.mk t ⁻¹' B) < 1 ∧
      E t < ((2 * (C + 1) : ℝ≥0) : ℝ≥0∞) := by
  let μ := volume.restrict (Ioo (T - 2) (T - 1))
  let β : ℝ → ℝ≥0∞ := fun t => (volume.prod volume) (Prod.mk t ⁻¹' B)
  let L : ℝ≥0 := 2 * (C + 1)
  have hβ : Measurable β := measurable_measure_prodMk_left hB
  have hβint : ∫⁻ t, β t < 1 / 2 := by rwa [← Measure.prod_apply hB]
  have hb : μ {t | 1 ≤ β t} < 1 / 2 := by
    have hh := meas_ge_le_lintegral_div (μ := volume) hβ.aemeasurable
      (by simp : (1 : ℝ≥0∞) ≠ 0) (by simp : (1 : ℝ≥0∞) ≠ ∞)
    calc
      μ {t | 1 ≤ β t} ≤ volume {t | 1 ≤ β t} := Measure.restrict_le_self _
      _ ≤ ∫⁻ t, β t := by simpa only [div_one] using hh
      _ < 1 / 2 := hβint
  have hL : (L : ℝ≥0∞) ≠ 0 := by dsimp [L]; positivity
  have hLr : L ≠ 0 := by dsimp [L]; positivity
  have hratio : (C : ℝ≥0∞) / (L : ℝ≥0∞) < 1 / 2 := by
    have hq : C / L < (1 / 2 : ℝ≥0) := by
      apply (div_lt_iff₀ (by dsimp [L]; positivity)).mpr
      have hid : (1 / 2 : ℝ≥0) * L = C + 1 := by
        dsimp only [L]
        rw [← mul_assoc]
        norm_num
      rw [hid]
      exact lt_add_one C
    have hq' := ENNReal.coe_lt_coe.mpr hq
    simpa only [ENNReal.coe_div hLr, ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0),
      ENNReal.coe_one, ENNReal.coe_ofNat] using hq'
  have he : μ {t | (L : ℝ≥0∞) ≤ E t} < 1 / 2 :=
    ((meas_ge_le_lintegral_div hE hL ENNReal.coe_ne_top).trans
      (ENNReal.div_le_div_right henergy _)).trans_lt hratio
  have hμ : μ (Ioo (T - 2) (T - 1)) = 1 := by
    simp only [μ, Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]
    have ht : T - 1 - (T - 2) = 1 := by ring
    rw [ht]
    norm_num
  have hbad : μ ({t | 1 ≤ β t} ∪ {t | (L : ℝ≥0∞) ≤ E t}) < 1 := by
    calc
      _ ≤ μ {t | 1 ≤ β t} + μ {t | (L : ℝ≥0∞) ≤ E t} := measure_union_le _ _
      _ < 1 / 2 + 1 / 2 := ENNReal.add_lt_add hb he
      _ = 1 := ENNReal.add_halves 1
  have hn : ¬ Ioo (T - 2) (T - 1) ⊆
      {t | 1 ≤ β t} ∪ {t | (L : ℝ≥0∞) ≤ E t} := by
    intro hh
    have hm := measure_mono hh (μ := μ)
    rw [hμ] at hm
    exact hm.not_gt hbad
  obtain ⟨t, ht, hn⟩ := Set.not_subset.mp hn
  exact ⟨t, ht, lt_of_not_ge (fun h => hn (Or.inl h)),
    lt_of_not_ge (fun h => hn (Or.inr h))⟩

end RicciFlow.MeasureTheory
