/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.IsLUB

/-!
# Measure bounds at a supremum of thresholds
-/

open MeasureTheory Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u v

namespace MeasureTheory
/-- A uniform bound on strict sublevel-set measures holds at the supremum of any
nonempty family of thresholds; no measurability of the function is required. -/
theorem measure_lt_sSup_le
    {X : Type u} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) {A : Set ℝ≥0∞} (hA : A.Nonempty)
    {c : ℝ≥0∞} (h : ∀ a ∈ A, μ {x | f x < a} ≤ c) :
    μ {x | f x < sSup A} ≤ c := by
  obtain ⟨a, ha, hale, hat, haA⟩ := (isLUB_sSup A).exists_seq_monotone_tendsto hA
  have hset : {x | f x < sSup A} = ⋃ n, {x | f x < a n} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      exact (hat.eventually (isOpen_Ioi.mem_nhds hx)).exists
    · rintro ⟨n, hn⟩
      exact hn.trans_le (hale n)
  rw [hset, (show Monotone (fun n => {x | f x < a n}) from
    fun m n hmn x hx => hx.trans_le (ha hmn)).measure_iUnion]
  exact iSup_le (fun n => h (a n) (haA n))
end MeasureTheory
