/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceFlowIsometry

/-! # Conjugate-flow convergence under transport along flow isometries

Convergence of conjugate heat flows within a correspondence (journal Definition 6.7, Paper II
`Def_CHF_convergence_within_CF`) is invariant under transport of the correspondence along flow
isometries (Paper II, "Isometry between metric flows"), once each restricted conjugate flow is
pushed forward by the restricted isometry.

The transported correspondence keeps the embedding times, so the time clauses and the
exceptional sets are literally shared. Its embeddings are the original embeddings composed with
the slice isometries, so each Wasserstein term is the same probability measure, by one
composition of pushforwards.
-/

set_option autoImplicit false

open Set
open scoped ENNReal Topology

universe u v

namespace Bamler.MetricFlow.Correspondence

/-- **Transport invariance of conjugate-flow convergence.** Transporting a correspondence along
flow isometries `e o : G o → F o` preserves convergence within it of conjugate heat flows on the
truncations `S o`, uniformly over `J`, with the same exceptional sets, once each restricted
conjugate flow is pushed forward by the restricted isometry. -/
theorem conjugateFlowConvergesWithin_transportFlowIsometry_iff
    {I : Option ℕ → Set ℝ} {F G : ∀ o, MetricFlow.{u} (I o)}
    {A : Set ℝ} (C : Correspondence.{u, v} F A)
    (e : ∀ o, FlowIsometry (G o) (F o))
    (S : Option ℕ → Set ℝ) (hS : ∀ o, S o ⊆ I o)
    (μ : ∀ o, ((G o).restrict (hS o)).ConjugateHeatFlow) (J : Set ℝ) :
    (C.transportFlowIsometry e).ConjugateFlowConvergesWithin S hS μ J ↔
      C.ConjugateFlowConvergesWithin S hS
        (fun o => ((e o).restrict (hS o)).mapConjugateHeatFlow (μ o)) J := by
  have key : ∀ (k : Option ℕ) (t : ℝ) (h : t ∈ S k) (hc : t ∈ C.times k),
      ((μ k).probability ⟨t, h⟩).map ((C.transportFlowIsometry e).embedding k ⟨t, hc⟩) =
        ((((e k).restrict (hS k)).mapConjugateHeatFlow (μ k)).probability ⟨t, h⟩).map
          (C.embedding k ⟨t, hc⟩) := by
    intro k t h hc
    exact (MeasureTheory.ProbabilityMeasure.map_map ((μ k).probability ⟨t, h⟩)
      (C.measurable_embedding k ⟨t, hc⟩) ((e k).measurable_slice ⟨t, hS k h⟩)).symm
  unfold ConjugateFlowConvergesWithin
  constructor
  · rintro ⟨hJ, hJn, E, hE, hev, hvol, hW⟩
    refine ⟨hJ, hJn, E, hE, hev, hvol, fun ε hε => ?_⟩
    filter_upwards [hW ε hε] with n hn t ht h0 hc htE
    have hle := hn t ht h0 hc htE
    rw [key (some n) t ht hc.1, key none t h0 hc.2] at hle
    exact hle
  · rintro ⟨hJ, hJn, E, hE, hev, hvol, hW⟩
    refine ⟨hJ, hJn, E, hE, hev, hvol, fun ε hε => ?_⟩
    filter_upwards [hW ε hε] with n hn t ht h0 hc htE
    have hle := hn t ht h0 hc htE
    rw [← key (some n) t ht hc.1, ← key none t h0 hc.2] at hle
    exact hle

end Bamler.MetricFlow.Correspondence
