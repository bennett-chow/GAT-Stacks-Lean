/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Filter.DiagonalPairSelection
import RicciFlow.MeasureTheory.GromovWassersteinOne.SequenceEmbedding
import RicciFlow.MeasureTheory.WassersteinOne.Space
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
/-! # Simultaneous ambient limits for countably many probability families
One subsequence and one ambient work for every member of the supplied countable
family. No uniform moment bound over the family is assumed.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter TopologicalSpace
open scoped ENNReal Topology
namespace Metric.CommonEmbedding
universe u
/-- Countably many probability families with vanishing costs in the same
pairwise ambients have one subsequence and one complete separable ambient in
which every family has an actual primal-W1 limit. -/
theorem exists_subsequence_simultaneous_realization
    (X : ℕ → Type u) [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    (μ : ℕ → ∀ n, ProbabilityMeasure (X n))
    (e : ∀ m n, CommonEmbedding (X m) (X n))
    (hcost : ∀ k, Tendsto (fun p : ℕ × ℕ =>
      (e p.1 p.2).cost (μ k p.1) (μ k p.2)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : SeparableSpace Z)
        (_ : MeasurableSpace Z) (_ : BorelSpace Z) (i : ∀ n, X (φ n) → Z),
        (∀ n, Isometry (i n)) ∧ ∃ ρ : ℕ → ProbabilityMeasure Z, ∀ k,
          Tendsto (fun n => wassersteinOnePrimal ((μ k (φ n)).map (i n)) (ρ k))
            atTop (𝓝 0) := by
  obtain ⟨φ, hφ, hb⟩ := Filter.exists_strictMono_diagonal_pair_bound
    (fun k p => (e p.1 p.2).cost (μ k p.1) (μ k p.2)) hcost
    (fun n => 1 / (2 : ℝ≥0∞) ^ n)
    (fun n => ENNReal.div_pos_iff.mpr ⟨by norm_num, by finiteness⟩)
  obtain ⟨Z, mZ, cZ, sZ, bZ, BZ, i, hi, he⟩ :=
    exists_sequential_realization_forall (fun n => X (φ n))
      (fun n => e (φ n) (φ (n + 1)))
  have hex : ∀ k, ∃ ρ : ProbabilityMeasure Z,
      Tendsto (fun n => wassersteinOnePrimal ((μ k (φ n)).map (i n)) ρ)
        atTop (𝓝 0) := by
    intro k
    let p (n : ℕ) : WassersteinOne Z :=
      WassersteinOne.ofProbabilityMeasure ((μ k (φ n)).map (i n))
    have hc : CauchySeq p := by
      apply (cauchySeq_shift k).mp
      apply cauchySeq_of_edist_le_geometric_two 1 (by norm_num)
      intro n
      have hh := (he (fun j => μ k (φ j)) (n + k)).trans_le
        (hb (n + k) k (Nat.le_add_left k n)).le
      change wassersteinOnePrimal ((μ k (φ (n + k))).map (i (n + k)))
        ((μ k (φ (n + 1 + k))).map (i (n + 1 + k))) ≤ _
      have heq : n + 1 + k = n + k + 1 := Nat.add_right_comm n 1 k
      rw [heq]
      exact hh.trans (by gcongr <;> norm_num)
    obtain ⟨p₀, hp₀⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨p₀.toProbabilityMeasure, tendsto_iff_edist_tendsto_0.mp hp₀⟩
  choose ρ hρ using hex
  exact ⟨φ, hφ, Z, mZ, cZ, sZ, bZ, BZ, i, hi, ρ, hρ⟩
end Metric.CommonEmbedding
