/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Hausdorff
import HarmonicMaps.MeasureTheory.LipschitzImage
import HarmonicMaps.MeasureTheory.CriticalImage

/-!
# Full-rank parameter points above almost every Lipschitz image point
-/

section

open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

/-- Outside an actual Hausdorff-null spatial set, EVERY parameter preimage is
differentiable with injective derivative. In particular a later restriction
to any parameter subset does not change the exceptional spatial set. -/
theorem LipschitzWith.ae_all_preimages_injective_fderiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {f : E → F} {C : ℝ≥0} (hf : LipschitzWith C f) :
    ∀ᵐ y ∂(Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F),
      ∀ a : E, f a = y → DifferentiableAt ℝ f a ∧
        Function.Injective (fderiv ℝ f a) := by
  let B₁ : Set F := f '' {a | ¬DifferentiableAt ℝ f a}
  let B₂ : Set F := f '' {a | DifferentiableAt ℝ f a ∧
    ¬Function.Injective (fderiv ℝ f a)}
  have hnull : (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F)
      (B₁ ∪ B₂) = 0 :=
    measure_union_null hf.hausdorffMeasure_image_nondifferentiable_eq_zero
      (Measure.hausdorffMeasure_image_critical_eq_zero f)
  have hout : ∀ᵐ y ∂(Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F),
      y ∉ B₁ ∪ B₂ := by
    apply ae_iff.mpr
    exact measure_mono_null (fun y hy => not_not.mp hy) hnull
  filter_upwards [hout] with y hy
  rintro a rfl
  have hdiff : DifferentiableAt ℝ f a := by
    by_contra h
    exact hy (Or.inl ⟨a, h, rfl⟩)
  refine ⟨hdiff, ?_⟩
  intro a₁ a₂ heq
  by_contra hne
  exact hy (Or.inr ⟨a, ⟨hdiff, fun hinj => hne (hinj heq)⟩, rfl⟩)

/-- Almost every point of the image of an arbitrary parameter subset has a
full-rank preimage in that SAME subset. No measurability of the subset is needed. -/
theorem LipschitzWith.ae_exists_injective_fderiv_preimage
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {f : E → F} {C : ℝ≥0} (hf : LipschitzWith C f) (S : Set E) :
    ∀ᵐ y ∂(Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F),
      y ∈ f '' S → ∃ a ∈ S, f a = y ∧ DifferentiableAt ℝ f a ∧
        Function.Injective (fderiv ℝ f a) := by
  filter_upwards [hf.ae_all_preimages_injective_fderiv] with y hy
  rintro ⟨a, ha, hay⟩
  exact ⟨a, ha, hay, hy a hay⟩

end

end
