/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Lattice.Order
/-! # Vanishing measure of summable exceptional tails -/
universe u v w
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace MeasureTheory
/-- Summable measures force the measure of the union of each successive tail to zero. -/
theorem tendsto_measure_biUnion_ge_zero_of_summable {X : Type u} [MeasurableSpace X]
    (μ : Measure X) (E : ℕ → Set X) (hE : (∑' n, μ (E n)) ≠ ∞) :
    Tendsto (fun N => μ (⋃ n ≥ N, E n)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_sum_nat_add _ hE) (fun _ => bot_le)
  intro N
  dsimp only
  rw [iUnion_ge_eq_iUnion_nat_add]
  exact measure_iUnion_le _
end MeasureTheory
