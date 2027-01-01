/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Canonical gluing of an increasing family of compatible measure restrictions. -/

noncomputable section
open Set Filter
open scoped ENNReal
namespace MeasureTheory.Measure

theorem iSup_apply_of_directed {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : ι → Measure Ω) (hμ : Directed (· ≤ ·) μ) {s : Set Ω} (hs : MeasurableSet s) :
    (⨆ i, μ i) s = ⨆ i, μ i s := by
  let m : OuterMeasure Ω := ⨆ i, (μ i).toOuterMeasure
  have hm : ‹MeasurableSpace Ω› ≤ m.caratheodory := by
    intro t ht A
    simp only [m, OuterMeasure.iSup_apply, coe_toOuterMeasure]
    rw [ENNReal.iSup_add_iSup]
    · congr 1
      funext i
      exact (measure_inter_add_sdiff A ht).symm
    · intro i j
      obtain ⟨k, hik, hjk⟩ := hμ i j
      exact ⟨k, add_le_add (hik _) (hjk _)⟩
  have heq : (⨆ i, μ i) = m.toMeasure hm := by
    apply le_antisymm
    · apply iSup_le
      intro i
      apply Measure.le_iff.mpr
      intro A hA
      simp only [toMeasure_apply _ _ hA, m, OuterMeasure.iSup_apply]
      exact le_iSup (fun j => (μ j).toOuterMeasure A) i
    · apply Measure.le_iff.mpr
      intro A hA
      simp only [toMeasure_apply _ _ hA, m, OuterMeasure.iSup_apply]
      exact iSup_le fun i => (le_iSup μ i) A
  simp only [heq, toMeasure_apply _ _ hs, m, OuterMeasure.iSup_apply, coe_toOuterMeasure]

theorem iSup_restrict_of_compatible {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (A : ℕ → Set Ω) (hA : Monotone A)
    (hAm : ∀ n, MeasurableSet (A n))
    (hcompat : ∀ n, (μ (n + 1)).restrict (A n) = μ n) :
    Monotone μ ∧ ∀ n, (⨆ k, μ k).restrict (A n) = μ n := by
  have hμ : Monotone μ := monotone_nat_of_le_succ fun n =>
    (hcompat n) ▸ restrict_le_self
  have hfull (n : ℕ) : (μ n).restrict (A n) = μ n := by
    rw [← hcompat n, restrict_restrict (hAm n), inter_self]
  have heq (n k : ℕ) (hnk : n ≤ k) : (μ k).restrict (A n) = μ n := by
    induction k, hnk using Nat.le_induction with
    | base => exact hfull n
    | succ k hnk ih =>
      rw [← ih, ← hcompat k, restrict_restrict (hAm n), inter_eq_left.mpr (hA hnk)]
  refine ⟨hμ, fun n => ?_⟩
  ext s hs
  rw [restrict_apply hs, iSup_apply_of_directed μ hμ.directed_le (hs.inter (hAm n))]
  apply le_antisymm
  · apply iSup_le
    intro k
    by_cases hkn : k ≤ n
    · exact ((hμ hkn) _).trans (measure_mono inter_subset_left)
    · have hnk : n ≤ k := le_of_not_ge hkn
      have h := congrArg (fun ν : Measure Ω => ν s) (heq n k hnk)
      simpa only [restrict_apply hs] using h.le
  · have h := congrArg (fun ν : Measure Ω => ν s) (hfull n)
    rw [restrict_apply hs] at h
    exact h ▸ le_iSup (fun k => μ k (s ∩ A n)) n
theorem isLocallyFinite_iSup_of_compatible_open_cover
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsFiniteMeasure (μ n)]
    (A : ℕ → Set Ω) (hA : Monotone A) (hAo : ∀ n, IsOpen (A n))
    (hcover : ⋃ n, A n = univ)
    (hcompat : ∀ n, (μ (n + 1)).restrict (A n) = μ n) :
    IsLocallyFiniteMeasure (⨆ n, μ n) := by
  constructor
  intro x
  obtain ⟨n, hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, A n by rw [hcover]; trivial)
  refine ⟨A n, (hAo n).mem_nhds hn, ?_⟩
  have h := congrArg (fun ν : Measure Ω => ν univ)
    ((iSup_restrict_of_compatible μ A hA (fun n => (hAo n).measurableSet) hcompat).2 n)
  rw [restrict_apply MeasurableSet.univ, univ_inter] at h
  rw [h]
  exact measure_lt_top _ _

theorem eq_iSup_of_compatible_restrictions
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (A : ℕ → Set Ω) (hA : Monotone A)
    (hAm : ∀ n, MeasurableSet (A n)) (hcover : ⋃ n, A n = univ)
    (hcompat : ∀ n, (μ (n + 1)).restrict (A n) = μ n)
    (ν : Measure Ω) (hν : ∀ n, ν.restrict (A n) = μ n) : ν = ⨆ n, μ n := by
  have h := restrict_iUnion_congr.mpr (fun n =>
    (hν n).trans ((iSup_restrict_of_compatible μ A hA hAm hcompat).2 n).symm)
  simpa only [hcover, restrict_univ] using h
end MeasureTheory.Measure
