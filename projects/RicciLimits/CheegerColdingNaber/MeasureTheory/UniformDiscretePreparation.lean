/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.FiniteMeasureCover
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic

/-! Uniform countable-scale preparation on a large measurable subset. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace MeasureTheory

/-- Almost-everywhere eventual validity of measurable discrete-scale tests
becomes a common tail on a large measurable subset. This constructs the good
set and the tail index rather than assuming uniform admissibility. -/
theorem exists_uniform_tail_large_subset
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {G : Set X}
    (hG : MeasurableSet G) (hfin : μ G ≠ ∞) (P : ℕ → X → Prop)
    (hP : ∀ n, MeasurableSet {x | P n x})
    (hvalid : ∀ᵐ x ∂μ.restrict G, ∀ᶠ n in atTop, P n x)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ G' ⊆ G, MeasurableSet G' ∧ μ (G \ G') < ε ∧
      ∃ N : ℕ, ∀ x ∈ G', ∀ n ≥ N, P n x := by
  classical
  let B (N : ℕ) : Set X := ⋂ n ≥ N, {x | P n x}
  have hB (N : ℕ) : MeasurableSet (B N) :=
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hP n
  have hmono : Monotone B := by
    intro m n hmn x hx
    simp only [B, mem_iInter, mem_ofPred_eq] at hx ⊢
    exact fun k hk => hx k (hmn.trans hk)
  have hcover : μ (G \ ⋃ N, B N) = 0 := by
    have hh : ∀ᵐ x ∂μ, x ∈ G → x ∈ ⋃ N, B N := by
      apply (ae_restrict_iff' hG).mp
      filter_upwards [hvalid] with x hx
      obtain ⟨N, hN⟩ := eventually_atTop.1 hx
      exact mem_iUnion.mpr ⟨N, by simpa only [B, mem_iInter, mem_ofPred_eq] using hN⟩
    exact (measure_eq_zero_iff_ae_notMem).mpr (hh.mono fun x hx hg => hg.2 (hx hg.1))
  obtain ⟨q, hq⟩ := exists_finset_measure_sdiff_lt μ hG hfin B hB hcover hε
  let N := q.sup id
  have hqB : (⋃ n ∈ q, B n) ⊆ B N := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hx
    exact hmono (Finset.le_sup (f := id) hn) hxn
  refine ⟨G ∩ B N, inter_subset_left, hG.inter (hB N), ?_, N, ?_⟩
  · apply (measure_mono ?_).trans_lt hq
    intro x hx
    exact ⟨hx.1, fun hh => hx.2 ⟨hx.1, hqB hh⟩⟩
  · intro x hx n hn
    exact mem_iInter₂.mp hx.2 n hn
end MeasureTheory
