/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Measure.Regular

/-! # Compact-open sandwiches of measurable sets

Journal Lemma 2.1(a): for a probability measure on a complete separable metric space, every Borel
set `A` and every `ε > 0` admit a compact `K ⊆ A` and an open `O ⊇ A` with `μ(O \ K) ≤ ε`.

`MeasurableSet.exists_isCompact_isOpen_sdiff_lt` proves this for every outer regular measure that is
inner regular for finite-measure sets with respect to compact sets, and every measurable set of
finite measure. Mathlib provides both regularity instances for finite Borel measures on complete
separable metric spaces (Ulam's theorem and outer regularity on metric spaces).
-/

open MeasureTheory Set
open scoped ENNReal

namespace MeasurableSet

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α}

/-- **Journal Lemma 2.1(a).** A measurable set of finite measure lies between a compact set and an
open set whose difference has measure less than any given `ε ≠ 0`. -/
theorem exists_isCompact_isOpen_sdiff_lt [OpensMeasurableSpace α] [T2Space α] [μ.OuterRegular]
    [μ.InnerRegularCompactLTTop] {A : Set α} (hA : MeasurableSet A) (h'A : μ A ≠ ∞)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K O : Set α, K ⊆ A ∧ A ⊆ O ∧ IsCompact K ∧ IsOpen O ∧ μ (O \ K) < ε := by
  have h2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨K, hKA, hK, hμK⟩ := hA.exists_isCompact_sdiff_lt h'A h2
  obtain ⟨O, hAO, hO, -, hμO⟩ := hA.exists_isOpen_sdiff_lt h'A h2
  refine ⟨K, O, hKA, hAO, hK, hO, ?_⟩
  calc μ (O \ K) ≤ μ ((O \ A) ∪ (A \ K)) := measure_mono fun x hx => by
        by_cases hxA : x ∈ A
        · exact Or.inr ⟨hxA, hx.2⟩
        · exact Or.inl ⟨hx.1, hxA⟩
    _ ≤ μ (O \ A) + μ (A \ K) := measure_union_le _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hμO hμK
    _ = ε := ENNReal.add_halves ε

end MeasurableSet
