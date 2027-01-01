/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCauchyLimit
import RicciFlow.Bamler.MetricFlow.PairDistanceWithin
/-! # Actual within-correspondence Cauchy limits of metric flow pairs -/
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Bamler.MetricFlowPair
open MetricFlow.Correspondence
universe u v

/-- Journal Lemma5.19: a within-correspondence Cauchy sequence of actual metric
flow pairs in complete ambient slices has an actual metric flow pair limit
retaining J, isometric embeddings into the SAME ORIGINAL ambient slices, and
convergence in the correspondence with that limit adjoined. Every original
flow, time domain and embedding is retained exactly by adjoinFlow.

The proof establishes the stronger arbitrary-ambient-time-set form: no interval
hypothesis or common actual time domain is needed. The paper's interval and
fully-J-defined inputs specialize directly; no moment assumption is introduced. -/
theorem exists_limit_within_of_cauchy {A J : Set ℝ}
    (P : ℕ → MetricFlowPair.{u} A)
    (C : MetricFlow.Correspondence.{u, v} (fun n => (P n).flow) A)
    [∀ t : A, CompleteSpace (C.Space t)]
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      fDistanceWithin P C i j J ≤ ENNReal.ofReal ε) :
    ∃ Q : MetricFlowPair.{u} A, Q.IsFullyDefinedOn J ∧
      ∃ (e : ∀ t, Q.flow.Slice t → C.Space ⟨t, Q.subset t.property⟩)
        (he : ∀ t, Isometry (e t)),
      Tendsto (fun n => (C.adjoinFlow Q.subset Q.flow e he).fDistanceWithin
        (some n) none (P n).conjugate Q.conjugate J) atTop (𝓝 0) := by
  obtain ⟨L, hLA, hJL, hnull, G, ν, e, he, hfull, hlim⟩ :=
    C.exists_conull_limit_within_of_cauchy (fun n => (P n).conjugate) hc
  exact ⟨⟨L, hLA, hnull, G, ν, hfull⟩, hJL, e, he, hlim⟩
end Bamler.MetricFlowPair
