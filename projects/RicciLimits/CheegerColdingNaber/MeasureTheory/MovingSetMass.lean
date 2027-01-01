/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.HausdorffMeasureLimit

/-! Portmanteau for moving sets captured by shrinking closed neighborhoods.
The moving sets need not be measurable; all masses are outer-measure values. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology ENNReal

namespace MeasureTheory.FiniteMeasure

/-- Weak finite-measure convergence controls moving-set outer mass
when every positive closed thickening of the closed target eventually captures it. -/
theorem limsup_measure_movingSet_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {B : ℕ → Set X} {S : Set X}
    (hS : IsClosed S)
    (hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, B n ⊆ cthickening ε S) :
    atTop.limsup (fun n => (μs n : Measure X) (B n)) ≤ (μ : Measure X) S := by
  have ht := tendsto_measure_cthickening_of_isClosed
    (μ := (μ : Measure X)) (s := S) ⟨1, by norm_num, measure_ne_top _ _⟩ hS
  have hseq := ht.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply ge_of_tendsto hseq
  apply Eventually.of_forall
  intro k
  have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
  calc
    _ ≤ atTop.limsup (fun n => (μs n : Measure X)
        (cthickening (1 / ((k : ℝ) + 1)) S)) := by
      refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [hB _ hk] with n hn
      exact measure_mono hn
    _ ≤ _ := limsup_measure_closed_le_of_tendsto hμ isClosed_cthickening

end MeasureTheory.FiniteMeasure
