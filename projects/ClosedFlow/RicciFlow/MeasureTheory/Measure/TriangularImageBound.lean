/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.TriangularLevelBox

/-! # Outer projected volume from two actual triangular coordinate bounds

No measurability of the selected set or its image is required. The target
is the literal time/two-real-level product volume used by successive coarea.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RicciFlow.MeasureTheory

/-- A triangular bound encloses every projected point in the explicit
measurable box, hence controls the image's outer volume. -/
theorem volume_image_le_of_triangular_coordinate_bounds
    {Z : Type*} (S : Set Z) (time y₀ y₁ : Z → ℝ)
    (a₀₀ a₁₀ a₁₁ c₀ c₁ t R C : ℝ) (ha₀₀ : 0 < a₀₀) (ha₁₁ : 0 < a₁₁)
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (htime : ∀ z ∈ S, time z ∈ Icc (t - 25 * R ^ 2) (t + 25 * R ^ 2))
    (hfirst : ∀ z ∈ S, |a₀₀ * (y₀ z - c₀)| ≤ C * R)
    (hsecond : ∀ z ∈ S, |a₁₀ * (y₀ z - c₀) + a₁₁ * (y₁ z - c₁)| ≤ C * R) :
    (volume.prod (volume.prod volume)) ((fun z => (time z, y₀ z, y₁ z)) '' S) ≤
      ENNReal.ofReal (200 * C ^ 2 * R ^ 4 / (a₀₀ * a₁₁)) := by
  have hsub : (fun z => (time z, y₀ z, y₁ z)) '' S ⊆
      Icc (t - 25 * R ^ 2) (t + 25 * R ^ 2) ×ˢ
        triangularLevelBox a₀₀ a₁₀ a₁₁ c₀ c₁ R C := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨htime z hz, ?_⟩
    have h0 := abs_le.mp (hfirst z hz)
    have h1 := abs_le.mp (hsecond z hz)
    have ha1 : a₁₁ ≠ 0 := ha₁₁.ne'
    change y₀ z ∈ Icc _ _ ∧ y₁ z ∈ Icc _ _
    constructor
    · constructor
      · have hh : -(C * R) / a₀₀ ≤ y₀ z - c₀ :=
          (div_le_iff₀ ha₀₀).mpr (by nlinarith only [h0.1])
        rw [neg_div] at hh
        linarith only [hh]
      · have hh : y₀ z - c₀ ≤ C * R / a₀₀ :=
          (le_div_iff₀ ha₀₀).mpr (by nlinarith only [h0.2])
        linarith only [hh]
    · constructor
      · apply (le_of_mul_le_mul_right (a := a₁₁) _ ha₁₁)
        field_simp [ha1]
        nlinarith only [h1.1]
      · apply (le_of_mul_le_mul_right (a := a₁₁) _ ha₁₁)
        field_simp [ha1]
        nlinarith only [h1.2]
  exact (measure_mono hsub).trans_eq
    (volume_parabolic_triangularLevelBox a₀₀ a₁₀ a₁₁ c₀ c₁ t R C ha₀₀ ha₁₁ hR hC)
end RicciFlow.MeasureTheory
