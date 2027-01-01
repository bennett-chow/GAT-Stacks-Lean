/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodMassTransfer
import RicciFlow.Bamler.MetricFlow.PointConvergenceSubsequence

/-! # Whole-slice transfer at an eventually admitted retained time -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Topology ENNReal NNReal
universe u v
namespace RicciFlow.Bamler.Structure

/-- At an actual retained limit time, eventual source mass control suffices.
All correspondence embeddings at that time are derived from pair convergence;
no embedding is required at any of the finitely many discarded source indices. -/
theorem conjugate_measure_parabolicNeighborhood_slice_le_of_eventually_defined_le
    {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    (hconv : MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) (hTimes : (P none).times.OrdConnected)
    (x : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    {T : ℝ} (hT : T ∈ (P none).times) (hTJ : T ∈ J)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ < p₁)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ (P none).times)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    {B : ℝ≥0∞}
    (hbound : ∀ᶠ n in atTop,
      ∃ (ht : T ∈ (P (some n)).times)
        (hb : ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times),
        ((P (some n)).conjugate.probability ⟨T, ht⟩ : Measure _) {y |
          (⟨⟨T, ht⟩, y⟩ : (P (some n)).flow.SpaceTime) ∈
            (P (some n)).flow.parabolicNeighborhood (x (some n)) A₁ m₁ p₁ hb} ≤ B) :
    ((P none).conjugate.probability ⟨T, hT⟩ : Measure _) {y |
      (⟨⟨T, hT⟩, y⟩ : (P none).flow.SpaceTime) ∈
        (P none).flow.parabolicNeighborhood (x none) A₀ m₀ p₀ hbase₀} ≤ B := by
  have hwin : Icc T T ⊆ (P none).times := by
    simpa only [Icc_self, singleton_subset_iff] using hT
  have hf := hconv.conjugateFlowConvergesWithinOnCompacts T T hwin
  have he := (hf.eventually_wassersteinOnePrimal_le ⟨hTJ, le_rfl, le_rfl⟩).1
  have hemb : ∀ᶠ n in atTop, T ∈ C.times (some n) ∧ T ∈ C.times none :=
    he.mono fun n hn => ⟨hn.2.1.1, hn.2.2.1⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hemb
  let κ := fun k : ℕ => k + N
  have hκ : StrictMono κ := fun _ _ hij => Nat.add_lt_add_right hij N
  have hE : ∀ o, T ∈ (C.reindex (Option.map κ)).times o := by
    intro o
    cases o with
    | none => exact (hN N le_rfl).2
    | some k => exact (hN (κ k) (Nat.le_add_left N k)).1
  refine conjugate_measure_parabolicNeighborhood_slice_le_of_eventually_le
    (hconv.comp_strictMono hκ) hI hTimes (fun o => x (o.map κ))
    (hx.comp_strictMono hκ) hE hTJ hA hm hp hbase₀ hbase₁ ?_
  filter_upwards [hκ.tendsto_atTop.eventually hbound] with k hk
  obtain ⟨ht, hb, hm⟩ := hk
  exact ⟨hb, hm⟩

end RicciFlow.Bamler.Structure
