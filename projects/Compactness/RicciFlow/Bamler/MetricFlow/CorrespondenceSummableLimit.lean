/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceAdjoinedConvergence
import RicciFlow.Bamler.MetricFlow.CorrespondenceConullLimitFlow
/-! # Actual same-ambient limits from summable consecutive comparisons -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v w
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}
/-- Summable actual consecutive comparisons in complete separable ambient
slices construct an actual conull full-support limit flow retaining J, its
isometries into the SAME slices, and convergence in the actual adjoined
correspondence. No limiting probabilities, kernels or flow laws are assumed.
The ambient and source universes agree in this internal construction. -/
theorem exists_conull_limit_within_of_summable_comparisons
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}
    (C : Correspondence.{u, u} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) J (r n))
    (hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞)
    (hr2 : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞) :
    ∃ (L : Set ℝ) (hLA : L ⊆ A), J ⊆ L ∧ volume (A \ L) = 0 ∧
      ∃ (G : MetricFlow.{u} L) (ν : G.ConjugateHeatFlow)
      (e : ∀ t, G.Slice t → C.Space ⟨t, hLA t.property⟩) (he : ∀ t, Isometry (e t)),
      (∀ t, (ν.probability t : Measure (G.Slice t)).support = univ) ∧
      Tendsto (fun n => (C.adjoinFlow hLA G e he).fDistanceWithin (some n) none (μ n) ν J)
        atTop (𝓝 0) := by
  obtain ⟨L, hLA, hJL, hnull, _, G, ν, e, he, hfull, hp, hk⟩ :=
    C.exists_conull_limit_flow_of_summable_comparisons μ B hr hr2
  exact ⟨L, hLA, hJL, hnull, G, ν, e, he, hfull,
    C.tendsto_fDistanceWithin_adjoin_of_summable_comparisons μ B hr hr2
      hLA hJL hnull G ν e he hfull hp hk⟩
end Bamler.MetricFlow.Correspondence
