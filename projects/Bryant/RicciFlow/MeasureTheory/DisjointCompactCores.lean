/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! # Capturing measure in disjoint compact subsets of a countable cover -/
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology ENNReal NNReal
namespace MeasureTheory.Measure
variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [Countable ι]

/-- A countable measurable cover of high mass contains finitely many pairwise disjoint
compact cores of any strictly smaller total mass, each lying in a single member. -/
theorem exists_disjoint_compact_cores (μ : Measure X) [IsFiniteMeasure μ]
    [InnerRegularCompactLTTop μ] (U : ι → Set X) (hU : ∀ i, MeasurableSet (U i))
    (q : ℝ≥0) (hq : (q : ℝ≥0∞) < μ (⋃ i, U i)) :
    ∃ (I : Finset ℕ) (j : ℕ → ι) (K : ℕ → Set X),
      (∀ n, IsCompact (K n) ∧ K n ⊆ U (j n)) ∧ Pairwise (Disjoint on K) ∧
      (q : ℝ) < ∑ n ∈ I, μ.real (K n) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hi => simp at hq
  | inr hi =>
    obtain ⟨j,hj⟩ := exists_surjective_nat ι
    let D := disjointed (U ∘ j)
    have hm : ∀ n, MeasurableSet (D n) := .disjointed (fun n => hU (j n))
    have hd : Pairwise (Disjoint on D) := disjoint_disjointed _
    have hsum : (q : ℝ≥0∞) < ⨆ I : Finset ℕ, ∑ n ∈ I, μ (D n) := by
      rw [← ENNReal.tsum_eq_iSup_sum, ← measure_iUnion hd hm]
      simpa only [D, iUnion_disjointed, Function.comp_def, hj.iUnion_comp U] using hq
    obtain ⟨I,hI⟩ := lt_iSup_iff.mp hsum
    let T := ∑ n ∈ I, μ.real (D n)
    have hT : (q : ℝ) < T := by
      have hfin : (∑ n ∈ I, μ (D n)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun n _ => measure_ne_top μ (D n)
      have h := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hfin).mpr hI
      simpa only [T, Measure.real, ENNReal.coe_toReal,
        ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
        using h
    let δ := (T - (q : ℝ)) / ((I.card : ℝ) + 1)
    have hden : 0 < (I.card : ℝ) + 1 := by positivity
    have hδ : 0 < δ := div_pos (sub_pos.mpr hT) hden
    choose K hK hcomp hgt using fun n => (hm n).exists_isCompact_lt_add (measure_ne_top μ _)
      (ENNReal.ofReal_ne_zero_iff.mpr hδ)
    refine ⟨I,j,K,fun n => ⟨hcomp n,(hK n).trans (disjointed_le _ _)⟩,
      fun m n h => (hd h).mono (hK m) (hK n),?_⟩
    have hbound (n : ℕ) : μ.real (D n) ≤ μ.real (K n) + δ := by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨measure_ne_top μ (K n), ENNReal.ofReal_ne_top⟩) (hgt n).le
      simpa only [Measure.real, ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hδ.le] using h
    have htot : T ≤ (∑ n ∈ I, μ.real (K n)) + I.card * δ := by
      simpa only [T,Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (fun n (_ : n ∈ I) => hbound n)
    have he : δ * ((I.card : ℝ) + 1) = T - (q : ℝ) := div_mul_cancel₀ _ hden.ne'
    nlinarith

end MeasureTheory.Measure
