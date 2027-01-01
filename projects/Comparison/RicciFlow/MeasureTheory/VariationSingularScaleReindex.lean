/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.MeasureTheory.VariationSingularScale

/-! Restricting a family of variation inequalities lowers its singular scale. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace MeasureTheory
variable {X J K : Type*} [MeasurableSpace X]

/-- Selecting any subfamily of variation-to-mass inequalities cannot raise
the singular scale. Repeated indices are permitted. -/
theorem variationSingularScale_comp_le (B : ℝ → Set X) (V W : J → Measure X)
    (f : K → J) (δ R : ℝ) :
    variationSingularScale B (V ∘ f) (W ∘ f) δ R ≤
      variationSingularScale B V W δ R := by
  have hcap : max 0 R ∈ {s : ℝ | 0 ≤ s ∧ ∀ r : ℝ, s ≤ r → r < R → ∀ j,
      ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal δ * W j (B r)} :=
    ⟨le_max_left _ _, fun r hr hrR =>
      (not_lt_of_ge ((le_max_right _ _).trans hr) hrR).elim⟩
  apply le_csInf ⟨max 0 R, hcap⟩
  intro s hs
  apply csInf_le (show BddBelow {s : ℝ | 0 ≤ s ∧ ∀ r : ℝ, s ≤ r → r < R → ∀ j,
      ENNReal.ofReal (r ^ 2) * (V ∘ f) j (B r) ≤
        ENNReal.ofReal δ * (W ∘ f) j (B r)} from ⟨0, fun _ ht => ht.1⟩)
  exact ⟨hs.1, fun r hsr hrR j => hs.2 r hsr hrR (f j)⟩

/-- Reindexing through a surjection preserves all singular-scale inequalities,
even when some indices are repeated. -/
theorem variationSingularScale_comp_of_surjective (B : ℝ → Set X)
    (V W : J → Measure X) {f : K → J} (hf : Function.Surjective f) (δ R : ℝ) :
    variationSingularScale B (V ∘ f) (W ∘ f) δ R =
      variationSingularScale B V W δ R := by
  unfold variationSingularScale
  congr 1
  ext s
  constructor
  · rintro ⟨hs, hh⟩
    refine ⟨hs, fun r hsr hrR j => ?_⟩
    obtain ⟨a, rfl⟩ := hf j
    exact hh r hsr hrR a
  · rintro ⟨hs, hh⟩
    exact ⟨hs, fun r hsr hrR j => hh r hsr hrR (f j)⟩
end MeasureTheory
