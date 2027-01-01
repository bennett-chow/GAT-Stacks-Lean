/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Order.ScaleDescent

/-! A scale-descent covering criterion requiring coarse entry only for uncovered points. -/

noncomputable section
open Set
namespace Set

/-- Only uncovered target points need a coarse entry. This form permits an
initial-coverage alternative in the geometric entry theorem. -/
theorem subset_iUnion_of_uncovered_scale_contraction {X ι : Type*}
    (A : ι → ℝ → Set X) (ρ : ι → ℝ) {K : Set X} {ℓ R q : ℝ}
    (hℓ : 0 < ℓ) (hfloor : ∀ i, ℓ ≤ ρ i) (hq : 0 < q) (hq1 : q < 1)
    (hentry : ∀ w ∈ K, (∀ i, w ∉ A i (ρ i)) →
      ∃ i r, ρ i ≤ r ∧ r ≤ R ∧ w ∈ A i r)
    (hstep : ∀ w ∈ K, (∀ i, w ∉ A i (ρ i)) →
      ∀ i r, ρ i ≤ r → r ≤ R → w ∈ A i r →
        ∃ j s, ρ j ≤ s ∧ s ≤ R ∧ w ∈ A j s ∧ s ≤ q * r) :
    K ⊆ ⋃ i, A i (ρ i) := by
  have hh : K \ (⋃ i, A i (ρ i)) ⊆ ⋃ i, A i (ρ i) := by
    apply subset_iUnion_of_scale_contraction A ρ hℓ hfloor hq hq1
    · intro w hw
      exact hentry w hw.1 (fun i hi => hw.2 (mem_iUnion.mpr ⟨i, hi⟩))
    · intro w hw hn
      exact hstep w hw.1 hn
  intro w hw
  by_contra hn
  exact hn (hh ⟨hw, hn⟩)

end Set
