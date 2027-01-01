/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.ProbabilityMap
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin

/-!
# Fixed finite labels for rational probabilities
-/

open MeasureTheory ProbabilityMeasure Set Function
open scoped ENNReal

universe u v

namespace MeasureTheory.ProbabilityMeasure
/-- A rational probability on at most `N` points is a pushforward of a
probability on `Fin N`, with the same denominator and weights in `Fin (N+1)`.
Unused labels have zero mass. -/
theorem exists_fin_rational_labeling
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    (μ : ProbabilityMeasure X) {N : ℕ} (hcard : Fintype.card X ≤ N)
    (hweight : ∀ x, ∃ m : ℕ, m ≤ N ∧ (μ : Measure X).real {x} = (m : ℝ) / N) :
    ∃ (a : Fin N → X) (ρ : ProbabilityMeasure (Fin N)) (w : Fin N → Fin (N + 1)),
      ρ.map a = μ ∧ ∀ i, (ρ : Measure (Fin N)).real {i} = ((w i).val : ℝ) / N := by
  classical
  let : Nonempty X := μ.nonempty
  let e : X ↪ Fin N := (Fintype.equivFin X).toEmbedding.trans (Fin.castLEEmb hcard)
  let a : Fin N → X := Function.invFun e
  let ρ := μ.map e
  have hleft : LeftInverse a e := Function.leftInverse_invFun e.injective
  have hmap : ρ.map a = μ := by
    rw [ProbabilityMeasure.map_map μ (measurable_of_finite a) (measurable_of_finite e),
      hleft.comp_eq_id, ProbabilityMeasure.map_id]
  have hatom (i : Fin N) :
      (ρ : Measure (Fin N)).real {i} = (μ : Measure X).real (e ⁻¹' {i}) := by
    simp only [ρ, ProbabilityMeasure.toMeasure_map, measureReal_def,
      Measure.map_apply (measurable_of_finite e) (measurableSet_singleton i)]
  have hw (i : Fin N) : ∃ w : Fin (N + 1),
      (ρ : Measure (Fin N)).real {i} = (w.val : ℝ) / N := by
    by_cases hi : ∃ x, e x = i
    · obtain ⟨x, rfl⟩ := hi
      obtain ⟨m, hm, hmx⟩ := hweight x
      have hpre : e ⁻¹' {e x} = {x} := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, e.injective.eq_iff]
      exact ⟨⟨m, Nat.lt_succ_of_le hm⟩, by rw [hatom, hpre, hmx]⟩
    · have hpre : e ⁻¹' {i} = ∅ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun h => hi ⟨x, h⟩
      exact ⟨⟨0, Nat.zero_lt_succ N⟩, by simp [hatom, hpre]⟩
  choose w hw using hw
  exact ⟨a, ρ, w, hmap, hw⟩
end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure
/-- Real singleton masses determine a probability on a countable space. -/
theorem ext_real_singleton {X : Type*}
    [MeasurableSpace X] [Countable X] (μ ν : ProbabilityMeasure X)
    (h : ∀ x, (μ : Measure X).real {x} = (ν : Measure X).real {x}) : μ = ν := by
  apply Subtype.ext
  apply Measure.ext_of_singleton
  intro x
  calc
    (μ : Measure X) {x} = ENNReal.ofReal ((μ : Measure X).real {x}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = ENNReal.ofReal ((ν : Measure X).real {x}) := congrArg ENNReal.ofReal (h x)
    _ = (ν : Measure X) {x} := ENNReal.ofReal_toReal (measure_ne_top _ _)
end MeasureTheory.ProbabilityMeasure
