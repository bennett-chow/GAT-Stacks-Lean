/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.CountableLipschitzCover
import Mathlib.MeasureTheory.Measure.Basic

/-!
# Combining countably many Lipschitz covers modulo null sets

This source-only candidate is intended for the actual countable terminal
pieces of the refinement forest. Arbitrary measures and nonmeasurable sets
are allowed; no finite-mass or measurability substitute is imposed.
-/

section

open Set MeasureTheory
open scoped NNReal
noncomputable section
namespace MeasureTheory.Measure

/-- Countably many sets covered almost everywhere by global Lipschitz images,
plus an actual null residual, give one sequence covering the original set.
The parameter space is unchanged, including a zero-dimensional space. -/
theorem exists_lipschitz_sequence_cover_ae_of_countable_pieces
    {X E I : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] [Countable I] (μ : Measure E)
    (W : Set E) (S : I → Set E)
    (hresidual : μ (W \ ⋃ i, S i) = 0)
    (hpieces : ∀ i, ∃ f : ℕ → X → E,
      (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
      μ (S i \ ⋃ j, range (f j)) = 0) :
    ∃ F : ℕ → X → E, (∀ j, ∃ K : ℝ≥0, LipschitzWith K (F j)) ∧
      μ (W \ ⋃ j, range (F j)) = 0 := by
  classical
  choose f hf hnull using hpieces
  obtain ⟨e, he⟩ := exists_surjective_nat (Option (I × ℕ))
  let G : Option (I × ℕ) → X → E := fun q =>
    match q with
    | none => fun _ => 0
    | some ij => f ij.1 ij.2
  let F := G ∘ e
  have hsub (i : I) : (⋃ j, range (f i j)) ⊆ ⋃ j, range (F j) := by
    intro y hy
    obtain ⟨j, x, hxy⟩ := mem_iUnion.mp hy
    obtain ⟨m, hm⟩ := he (some (i, j))
    refine mem_iUnion.mpr ⟨m, x, ?_⟩
    simpa only [F, Function.comp_apply, hm, G] using hxy
  refine ⟨F, ?_, ?_⟩
  · intro j
    cases hq : e j with
    | none =>
        refine ⟨0, ?_⟩
        simpa only [F, Function.comp_apply, hq, G] using
          (LipschitzWith.const (0 : E) : LipschitzWith 0 (fun _ : X => (0 : E)))
    | some ij =>
        simpa only [F, Function.comp_apply, hq, G] using hf ij.1 ij.2
  · have hcontain : (W \ ⋃ j, range (F j)) ⊆
        (W \ ⋃ i, S i) ∪ ⋃ i, (S i \ ⋃ j, range (f i j)) := by
      rintro y ⟨hyW, hyF⟩
      by_cases hyS : y ∈ ⋃ i, S i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hyS
        exact Or.inr (mem_iUnion.mpr ⟨i, hi, fun h => hyF (hsub i h)⟩)
      · exact Or.inl ⟨hyW, hyS⟩
    apply measure_mono_null hcontain
    exact measure_union_null hresidual ((measure_iUnion_null_iff).mpr hnull)

end MeasureTheory.Measure
end

end
