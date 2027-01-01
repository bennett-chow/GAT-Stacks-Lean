/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.Polar.Evaluation
import Mathlib.MeasureTheory.Integral.Average

/-! # Choosing a spherical boundary by averaging the ambient curvature of its collar -/

noncomputable section
open Metric Set MeasureTheory
open scoped ENNReal
namespace DifferentialGeometry.FourManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [Nontrivial E]

/-- Euclidean radial measure of an annular family of hypersurfaces. -/
theorem volumeIoiPow_Ico (d : ℕ) (a b : Ioi (0 : ℝ)) (hab : a ≤ b) :
    Measure.volumeIoiPow d (Ico a b) =
      ENNReal.ofReal ((b.val^(d+1) - a.val^(d+1)) / (d+1)) := by
  have he : Ico a b = Iio b \ Iio a := by ext r; simp
  rw [he,measure_sdiff (Iio_subset_Iio hab) measurableSet_Iio.nullMeasurableSet
    (by rw [Measure.volumeIoiPow_apply_Iio]; finiteness),Measure.volumeIoiPow_apply_Iio,
    Measure.volumeIoiPow_apply_Iio,
    ← ENNReal.ofReal_sub _ (div_nonneg (pow_nonneg a.property.le _) (by positivity)),
    sub_div]

/-- On some sphere of the given annulus, the surface integral per unit angular measure
is at most the ambient annular integral divided by the radial mass of the interval. -/
theorem exists_sphere_slice_le_annular_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    (a b : Ioi (0 : ℝ)) (hab : a < b) (f : E → ℝ≥0∞) (hf : Measurable f) :
    let d := Module.finrank ℝ E - 1
    let U := {x : E | ‖x‖ ∈ Ico a.val b.val}
    ∃ r ∈ Ico a.val b.val, (∫⁻ u : sphere (0:E) 1, f (r • u.val) ∂μ.toSphere) ≤
      (∫⁻ x in U, f x ∂μ) / ENNReal.ofReal ((b.val^(d+1) - a.val^(d+1)) / (d+1)) := by
  let d := Module.finrank ℝ E - 1
  let ν := Measure.volumeIoiPow d
  let U := {x : E | ‖x‖ ∈ Ico a.val b.val}
  let J := Ico a b
  let F (z : sphere (0:E) 1 × Ioi (0:ℝ)) := f (z.2.val • z.1.val)
  let s (r : Ioi (0:ℝ)) := ∫⁻ u : sphere (0:E) 1, f (r.val • u.val) ∂μ.toSphere
  have hU : MeasurableSet U := continuous_norm.measurable measurableSet_Ico
  have hF : Measurable F :=
    hf.comp ((measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst))
  have hs : Measurable s := hF.lintegral_prod_left'
  have hA : 0 < (b.val^(d+1) - a.val^(d+1)) / (d+1:ℝ) :=
    div_pos (sub_pos.mpr (pow_lt_pow_left₀ (show a.val < b.val from hab) a.property.le
      (Nat.succ_ne_zero _))) (by positivity)
  have hJ : ν J = ENNReal.ofReal ((b.val^(d+1) - a.val^(d+1)) / (d+1)) :=
    volumeIoiPow_Ico d _ _ hab.le
  have heq : (∫⁻ r in J, s r ∂ν) = ∫⁻ x in U, f x ∂μ := by
    rw [← lintegral_indicator measurableSet_Ico,← lintegral_indicator hU,
      lintegral_polar_prod μ,lintegral_prod_symm']
    · apply lintegral_congr
      intro r
      by_cases hr : r ∈ J
      · rw [indicator_of_mem hr]
        change r.val ∈ Ico a.val b.val at hr
        apply lintegral_congr
        intro u
        symm
        apply indicator_of_mem
        change ‖r.val • u.val‖ ∈ Ico a.val b.val
        simpa only [norm_smul,Real.norm_of_nonneg r.property.le,
          mem_sphere_zero_iff_norm.mp u.property,mul_one] using hr
      · rw [indicator_of_notMem hr]
        change r.val ∉ Ico a.val b.val at hr
        apply (lintegral_zero ..).symm.trans
        apply lintegral_congr
        intro u
        symm
        apply indicator_of_notMem
        change ¬ ‖r.val • u.val‖ ∈ Ico a.val b.val
        simpa only [norm_smul,Real.norm_of_nonneg r.property.le,
          mem_sphere_zero_iff_norm.mp u.property,mul_one] using hr
    · exact (hf.indicator hU).comp ((measurable_subtype_coe.comp measurable_snd).smul
        (measurable_subtype_coe.comp measurable_fst))
  obtain ⟨r,hr,hle⟩ := exists_le_setLAverage (μ := ν) (s := J)
    (hJ ▸ (ENNReal.ofReal_pos.mpr hA).ne') (hJ ▸ ENNReal.ofReal_ne_top) hs.aemeasurable
  refine ⟨r.val,hr,?_⟩
  rwa [setLAverage_eq,heq,hJ] at hle

end DifferentialGeometry.FourManifold
