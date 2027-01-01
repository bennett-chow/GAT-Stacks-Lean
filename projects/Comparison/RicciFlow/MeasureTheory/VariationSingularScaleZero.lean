/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.VariationSingularScale

/-!
# Vanishing of the variation singular scale

The infimum in Cheeger--Naber Definition 1.30 vanishes exactly when the
variation estimate holds at every positive radius below the cap. This statement
does not claim attainment at a positive singular scale.
-/

noncomputable section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {X J : Type*} [MeasurableSpace X]

/-- A zero singular scale is equivalent to the variation estimate at every
positive radius below the cap. No continuity of the observation sets is needed. -/
theorem variationSingularScale_eq_zero_iff (B : ℝ → Set X) (V W : J → Measure X)
    (δ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    variationSingularScale B V W δ R = 0 ↔
      ∀ r : ℝ, 0 < r → r < R → ∀ j,
        ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal δ * W j (B r) := by
  constructor
  · intro h r hr hrR j
    exact variation_bound_of_singularScale_lt B V W δ hR (h.symm ▸ hr) hrR j
  · intro h
    apply le_antisymm _ (variationSingularScale_bounds B V W δ hR).1
    apply csInf_le (show BddBelow {s : ℝ | 0 ≤ s ∧ ∀ r : ℝ, s ≤ r → r < R → ∀ j,
        ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal δ * W j (B r)} from
      ⟨0, fun _ hs => hs.1⟩)
    refine ⟨le_rfl, fun r hr hrR j => ?_⟩
    rcases hr.eq_or_lt with hr | hr
    · subst r
      simp
    · exact h r hr hrR j

/-- If every variation measure vanishes, then every positive radius is good. -/
@[simp]
theorem variationSingularScale_zero (B : ℝ → Set X) (W : J → Measure X)
    (δ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    variationSingularScale B (fun _ => 0) W δ R = 0 := by
  rw [variationSingularScale_eq_zero_iff B (fun _ => 0) W δ hR]
  intro r hr hrR j
  simp

end MeasureTheory
