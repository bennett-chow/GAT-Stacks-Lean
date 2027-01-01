/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Transporting common density through a local comparison of measures -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Applying the same nonnegative density to two measures preserves domination. -/
theorem withDensity_le_of_measure_le {μ ν : Measure X} (h : μ ≤ ν) (w : X → ℝ≥0∞) :
    μ.withDensity w ≤ ν.withDensity w := by
  refine Measure.le_iff.mpr (fun T hT => ?_)
  rw [withDensity_apply _ hT, withDensity_apply _ hT]
  exact lintegral_mono' (Measure.restrict_mono le_rfl h) le_rfl

/-- Pushforward of a density that agrees with a pulled-back target density on the
source measure. No smoothness, injectivity or inverse to the map is required here. -/
theorem map_withDensity_eq_of_ae_comp {μ : Measure X} (e : X → Y) (he : Measurable e)
    (f : X → ℝ≥0∞) (w : Y → ℝ≥0∞) (hw : Measurable w) (hfw : f =ᵐ[μ] w ∘ e) :
    (μ.withDensity f).map e = (μ.map e).withDensity w := by
  rw [withDensity_congr_ae hfw]
  ext T hT
  rw [Measure.map_apply he hT, withDensity_apply _ (he hT), withDensity_apply _ hT,
    setLIntegral_map hT hw he]
  rfl

/-- Both volume distortion bounds persist after attaching a common density on
the window. This statement compares the complete measures, including all Borel subwindows. -/
theorem map_withDensity_comparison_on {μ : Measure X} {ν : Measure Y}
    (e : X → Y) (he : Measurable e) (K : Set X) (hK : MeasurableSet K)
    (hT : MeasurableSet (e '' K)) (f : X → ℝ≥0∞) (w : Y → ℝ≥0∞) (hw : Measurable w)
    (hfw : ∀ x ∈ K, f x = w (e x)) {a b : ℝ≥0∞}
    (h₁ : (μ.restrict K).map e ≤ a • ν.restrict (e '' K))
    (h₂ : ν.restrict (e '' K) ≤ b • (μ.restrict K).map e) :
    let m := ((μ.restrict K).withDensity f).map e
    let n := (ν.withDensity w).restrict (e '' K)
    m ≤ a • n ∧ n ≤ b • m := by
  have hmap := map_withDensity_eq_of_ae_comp (μ := μ.restrict K) e he f w hw
    ((ae_restrict_mem hK).mono hfw)
  dsimp only
  rw [hmap, restrict_withDensity hT]
  constructor
  · simpa only [withDensity_smul_measure] using withDensity_le_of_measure_le h₁ w
  · simpa only [withDensity_smul_measure] using withDensity_le_of_measure_le h₂ w
end MeasureTheory
