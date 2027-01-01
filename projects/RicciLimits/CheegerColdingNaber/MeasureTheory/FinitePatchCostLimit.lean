/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Weak probability convergence transports finite local energy costs. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace MeasureTheory

/-- The actual finite-region cost is continuous under weak convergence when
the limit measure gives zero mass to the region boundaries. The complementary
region is handled by the finite-union frontier inclusion. -/
theorem tendsto_finite_patch_energy_cost
    {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Fintype ι]
    {νi : ℕ → ProbabilityMeasure Z} {ν : ProbabilityMeasure Z}
    (hν : Tendsto νi atTop (𝓝 ν)) (A : ι → Set Z)
    (hbd : ∀ j, (ν : Measure Z) (frontier (A j)) = 0)
    (K : ι → ℝ) {C : ℕ → ℝ} {c : ℝ} (hC : Tendsto C atTop (𝓝 c)) :
    Tendsto (fun i => (∑ j, K j ^ 2 * (νi i : Measure Z).real (A j)) +
      C i ^ 2 * (νi i : Measure Z).real (⋃ j, A j)ᶜ) atTop
      (𝓝 ((∑ j, K j ^ 2 * (ν : Measure Z).real (A j)) +
        c ^ 2 * (ν : Measure Z).real (⋃ j, A j)ᶜ)) := by
  have hmass (V : Set Z) (hV : (ν : Measure Z) (frontier V) = 0) :
      Tendsto (fun i => (νi i : Measure Z).real V) atTop (𝓝 ((ν : Measure Z).real V)) :=
    (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure Z) V)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν hV)
  have hfront : frontier (⋃ j, A j) ⊆ ⋃ j, frontier (A j) := by
    simpa only [Finset.mem_univ, iUnion_true] using Finset.univ.frontier_biUnion_subset A
  have hnull : (ν : Measure Z) (frontier (⋃ j, A j)ᶜ) = 0 := by
    rw [frontier_compl]
    exact measure_mono_null hfront (measure_iUnion_null hbd)
  apply Tendsto.add
  · exact tendsto_finsetSum Finset.univ fun j _ => (hmass (A j) (hbd j)).const_mul (K j ^ 2)
  · exact (hC.pow 2).mul (hmass _ hnull)
end MeasureTheory
