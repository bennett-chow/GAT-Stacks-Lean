/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairSequentialComparisons
import RicciFlow.Bamler.MetricFlow.PairAdjoinedDistance
import RicciFlow.Bamler.MetricFlow.PairWithinLimit
/-! # Actual intrinsic limits from summable adjacent comparisons -/
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow.Correspondence Filter
open scoped ENNReal Topology
universe u v
variable {A J : Set ℝ} (P : ℕ → MetricFlowPair.{u} A)

/-- Actual adjacent comparisons with summable radii construct an actual
metric flow pair limit retaining J, with intrinsic distance tending to zero.
All ambient gluing and the full metric-flow limit are constructed. Squared-radius
summability is not an extra premise: the resulting within-Cauchy sequence uses
Lemma5.19, which constructs its own fast subsequence. -/
theorem exists_limit_of_summable_adjacent_comparisons
    (C : ∀ n, BinaryCorrespondence.{u, v} (P n) (P (n + 1))) {r : ℕ → ℝ}
    (B : ∀ n, (C n).AdmissibleComparison false true (P n).conjugate (P (n + 1)).conjugate J (r n))
    (hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞) :
    ∃ Q : MetricFlowPair.{u} A, Q.IsFullyDefinedOn J ∧
      Tendsto (fun n => fDistance (P n) Q J) atTop (𝓝 0) := by
  obtain ⟨D, hD, _, B', _, _⟩ := exists_complete_correspondence_of_adjacent_comparisons P C B
  let := hD
  have hJ : J ⊆ A \ ⋃ k ≥ 0, (B' k).exceptional := by
    intro t ht
    refine ⟨((B' 0).retained ht).1, ?_⟩
    intro hh
    obtain ⟨k, hk⟩ := mem_iUnion.mp hh
    obtain ⟨_, hh⟩ := mem_iUnion.mp hk
    exact ((B' k).retained ht).2 hh
  have hc := D.fDistanceWithin_cauchy_of_good_tail (fun n => (P n).conjugate) B' hr ⟨0, hJ⟩
  obtain ⟨Q, hQ, e, he, hlim⟩ := exists_limit_within_of_cauchy P D hc
  refine ⟨Q, hQ, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun n => fDistance_le_adjoinFlow_within P D Q e he n)
end Bamler.MetricFlowPair
