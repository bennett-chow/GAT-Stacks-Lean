/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularKernelCore
import Mathlib.Order.Disjointed

/-! # Disjoint compact cores subordinate to a finite cover

On an original regular initial slice a compact of large kernel mass may
meet several charts. Disjoint compact pieces avoid counting overlaps when
their images are transported to nearby times.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Retain disjoint compact pieces of a finite measurable cover, losing
at most the sum of the assigned mass tolerances. -/
theorem exists_disjoint_compact_chart_pieces {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {n : ℕ} (A : Fin n → Set X)
    (hA : ∀ j, MeasurableSet (A j)) (ε : Fin n → ℝ≥0∞) (hε : ∀ j, ε j ≠ 0) :
    ∃ K : Fin n → Set X, (∀ j, K j ⊆ A j ∧ IsCompact (K j)) ∧
      Pairwise (fun i j => Disjoint (K i) (K j)) ∧
      μ ((⋃ j, A j) \ ⋃ j, K j) ≤ ∑ j, ε j := by
  classical
  let B := disjointed A
  have hm (j : Fin n) : MeasurableSet (B j) := by
    rw [show B j = A j ∩ ⋂ k < j, (A k)ᶜ from disjointed_eq_inter_compl A j]
    exact (hA j).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hA k).compl)
  choose K hsub hcomp hsmall using fun j => (hm j).exists_isCompact_sdiff_lt
    (measure_ne_top μ _) (hε j)
  refine ⟨K, fun j => ⟨(hsub j).trans (disjointed_subset A j), hcomp j⟩,
    fun i j hij => (disjoint_disjointed A hij).mono (hsub i) (hsub j), ?_⟩
  have hcov : (⋃ j, A j) \ ⋃ j, K j ⊆ ⋃ j, B j \ K j := by
    rintro x ⟨hx, hn⟩
    rw [← iUnion_disjointed] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨j, hj, fun hk => hn (mem_iUnion.mpr ⟨j, hk⟩)⟩
  calc
    _ ≤ μ (⋃ j, B j \ K j) := measure_mono hcov
    _ ≤ ∑' j, μ (B j \ K j) := measure_iUnion_le _
    _ = ∑ j, μ (B j \ K j) := tsum_fintype _
    _ ≤ _ := Finset.sum_le_sum fun j _ => (hsmall j).le

end RicciFlow.VolumeDichotomy
