/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceProbabilityStability
import RicciFlow.Bamler.MetricFlow.PairConvergenceWithin
/-! # Probability bounds with only eventual retained embeddings -/
universe u v w
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ}
/-- A common variance bound at all present source copies of a retained time
passes to the actual target. Source embeddings are only eventually present,
as supplied by the exact Definition6.1 convergence contract. -/
theorem ConvergesWithin.variance_le
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, SeparableSpace (C.Space t)]
    (h : ConvergesWithin P C J) (t : (P none).times) (htJ : (t : ℝ) ∈ J)
    {V : ℝ≥0∞}
    (hv : ∀ n, ∀ ht : (t : ℝ) ∈ (P (some n)).times,
      metricVariance ((P (some n)).conjugate.probability ⟨t, ht⟩ :
        Measure ((P (some n)).flow.Slice ⟨t, ht⟩))
        ((P (some n)).conjugate.probability ⟨t, ht⟩) ≤ V) :
    metricVariance ((P none).conjugate.probability t : Measure ((P none).flow.Slice t))
      ((P none).conjugate.probability t) ≤ V := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h.2.1
  have htN n := hN (n + N) (Nat.le_add_left N n) htJ
  let tA : A := ⟨t, C.subset_ambient none (htN 0).2⟩
  exact C.variance_le_of_tendsto_within (fun o => (P o).conjugate)
    (fun n => some (n + N)) none tA (fun n => (htN n).1) (htN 0).2 htJ
    (h.2.2.comp (tendsto_add_atTop_nat N)) tendsto_const_nhds
    (Eventually.of_forall fun n => hv (n + N) _)

/-- Exact terminal metric-measure bounds pass through Definition6.1 at any
retained time, with only eventual source embeddings. Complete separable ambient
slices are available from the actual realization theorem6.5. -/
theorem ConvergesWithin.hasVarianceMassBounds
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, CompleteSpace (C.Space t)] [∀ t, SeparableSpace (C.Space t)]
    (h : ConvergesWithin P C J) (t : (P none).times) (htJ : (t : ℝ) ∈ J)
    {r : ℝ} {V : NNReal} {b : ℝ → ℝ}
    (hv : ∀ n, ∀ ht : (t : ℝ) ∈ (P (some n)).times,
      Compactness.HasVarianceMassBounds ((P (some n)).conjugate.probability ⟨t, ht⟩) r V b) :
    Compactness.HasVarianceMassBounds ((P none).conjugate.probability t) r V b := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h.2.1
  have htN n := hN (n + N) (Nat.le_add_left N n) htJ
  let tA : A := ⟨t, C.subset_ambient none (htN 0).2⟩
  exact C.hasVarianceMassBounds_of_tendsto_within (fun o => (P o).conjugate)
    (fun n => some (n + N)) none tA (fun n => (htN n).1) (htN 0).2 htJ
    (h.2.2.comp (tendsto_add_atTop_nat N))
    (Eventually.of_forall fun n => hv (n + N) _)
end Bamler.MetricFlowPair
