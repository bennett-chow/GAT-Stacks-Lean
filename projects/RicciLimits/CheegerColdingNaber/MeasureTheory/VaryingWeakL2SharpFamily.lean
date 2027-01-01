/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingWeakL2Family
import CheegerColdingNaber.MeasureTheory.VaryingWeakL2Norm

/-! A common weak L2 subsequence retains sharp eventual bounds for a countable family. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace MeasureTheory

/-- Eventual sharp bounds suffice for common weak L2 compactness; no initial
source index needs a supplied global bound, and every limit has the sharp norm. -/
theorem exists_weak_l2_family_subsequence_of_eventual_norm_bounds
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μ i).map (e i)) atTop (𝓝 ν))
    {ι : Type*} [Countable ι] (f : ∀ i, ι → Lp ℝ 2 (μ i : Measure (X i)))
    {C : ι → ℝ} (hC : ∀ α, 0 ≤ C α)
    (hf : ∀ α, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ‖f i α‖ ≤ C α + ε) :
    ∃ (σ : ℕ → ℕ) (w : ι → Lp ℝ 2 (ν : Measure Z)), StrictMono σ ∧
      (∀ α, ‖w α‖ ≤ C α) ∧
      ∀ α, ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, f (σ i) α x * T (e (σ i) x)
        ∂(μ (σ i) : Measure (X (σ i)))) atTop
        (𝓝 (∫ z, w α z * T z ∂(ν : Measure Z))) := by
  classical
  have hb (α : ι) : BddAbove (range (fun i => ‖f i α‖)) := by
    apply Filter.IsBoundedUnder.bddAbove_range
    exact ⟨C α + 1, hf α 1 zero_lt_one⟩
  choose B hB using hb
  obtain ⟨σ, w, hσ, _, htests⟩ := exists_weak_l2_family_subsequence_of_probability_map
    μ e hμ f (fun i α => hB α (mem_range_self i))
  refine ⟨σ, w, hσ, ?_, htests⟩
  intro α
  apply norm_le_of_varying_l2_scalar_tests
    (fun i => μ (σ i)) (fun i => e (σ i)) (hμ.comp hσ.tendsto_atTop)
    (fun i => f (σ i) α) (w α) (htests α) (hC α)
  intro ε hε
  exact hσ.tendsto_atTop.eventually (hf α ε hε)
end MeasureTheory
