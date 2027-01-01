/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Absolute continuity of cumulative measure functions

Measure-theoretic absolute continuity on a finite height band gives absolute
continuity of the actual real-valued cumulative function on that band. Mass
below the band need only be finite; it may have atoms or singular parts.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

/-- A finite absolutely continuous measure has an absolutely continuous
strict cumulative function on every compact interval. -/
theorem absolutelyContinuousOnInterval_real_Iio
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≪ volume) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun s => μ.real (Iio s)) a b := by
  let ρ : ℝ → ℝ := fun x => (μ.rnDeriv volume x).toReal
  have hρ : Integrable ρ := by
    simpa only [integrableOn_univ] using
      (integrableOn_toReal_rnDeriv (μ := μ) (ν := volume) (measure_ne_top μ univ))
  have hac := IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
    (c := a) (hρ.intervalIntegrable (a := a) (b := b)) left_mem_uIcc
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => μ.real (Iio a)) a b :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hconst.fun_add hac).congr
  intro s _
  have he := intervalIntegral.integral_Iio_sub_Iio' (hρ.integrableOn (s := Iio s))
    (hρ.integrableOn (s := Iio a))
  dsimp [ρ] at he ⊢
  rw [setIntegral_toReal_rnDeriv hμ, setIntegral_toReal_rnDeriv hμ] at he
  linarith

/-- Absolute continuity is local in height: an arbitrary measure has an
absolutely continuous cumulative function on `[a,b]` if its mass below `b`
is finite and its restriction to the closed band is absolutely continuous.
No assumption excludes singular mass below `a`. -/
theorem absolutelyContinuousOnInterval_real_Iio_of_restrict
    (μ : Measure ℝ) {a b : ℝ} (hab : a ≤ b) (hfinite : μ (Iic b) ≠ ∞)
    (hac : μ.restrict (Icc a b) ≪ volume) :
    AbsolutelyContinuousOnInterval (fun s => μ.real (Iio s)) a b := by
  let ν := μ.restrict (Icc a b)
  have hband : μ (Icc a b) ≠ ∞ := measure_ne_top_of_subset Icc_subset_Iic_self hfinite
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hband
  have hν := absolutelyContinuousOnInterval_real_Iio ν hac a b
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => μ.real (Iio a)) a b :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hconst.fun_add hν).congr
  intro s hs
  have hs' : a ≤ s ∧ s ≤ b := by simpa only [uIcc_of_le hab, mem_Icc] using hs
  have he : Iio s ∩ Icc a b = Ico a s := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, h.2.le.trans hs'.2⟩
  change μ.real (Iio a) + (μ.restrict (Icc a b)).real (Iio s) = μ.real (Iio s)
  rw [measureReal_restrict_apply measurableSet_Iio, he,
    ← measureReal_union (show Disjoint (Iio a) (Ico a s) by
      exact disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hy.1) hx)) measurableSet_Ico
      (measure_ne_top_of_subset (fun _ hx => hx.le.trans hab) hfinite)
      (measure_ne_top_of_subset (fun _ hx => hx.2.le.trans hs'.2) hfinite),
    Iio_union_Ico_eq_Iio hs'.1]

/-- The sublevel measure of an actual measurable function is absolutely
continuous on a finite height band when its localized distribution is
absolutely continuous. This formulation does not require a finite total measure. -/
theorem absolutelyContinuousOnInterval_sublevelMeasure
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ}
    (hf : Measurable f) {a b : ℝ} (hab : a ≤ b)
    (hfinite : μ {x | f x ≤ b} ≠ ∞)
    (hac : (μ.restrict (f ⁻¹' Icc a b)).map f ≪ volume) :
    AbsolutelyContinuousOnInterval (fun s => μ.real {x | f x < s}) a b := by
  have h := absolutelyContinuousOnInterval_real_Iio_of_restrict (μ.map f) hab
    (by rw [map_apply hf measurableSet_Iic]; exact hfinite)
    (by simpa only [restrict_map hf measurableSet_Icc] using hac)
  apply h.congr
  intro s _
  simp only [measureReal_def, map_apply hf measurableSet_Iio]
  rfl

end MeasureTheory.Measure
