/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin

/-! # Greatest-time point convergence from actual terminal-kernel convergence -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped Topology ENNReal
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}

theorem pointConvergesWithin_of_terminalKernel_converges
    (C : Correspondence.{u, v} F A) {T : ℝ} (hT : ∀ o, IsGreatest (I o) T)
    (x : ∀ o, (F o).Slice ⟨T, (hT o).1⟩)
    (h : ConjugateFlowConvergesWithinOnCompacts C I (fun _ => subset_rfl)
      (fullConjugate fun o => (F o).conjugateHeatKernelOfGreatest (hT o) (x o)) J) :
    C.PointConvergesWithin (fun o => ⟨T, (hT o).1⟩) x J := by
  rw [pointConvergesWithin_iff]
  refine ⟨tendsto_const_nhds, ?_⟩
  intro a b hab
  obtain ⟨hJ, heJ, E, hE, hgood, hvol, hw⟩ := h a b (hab.trans inter_subset_left)
  have htT {t : ℝ} (ht : t ∈ Icc a b) : t < T := (hab ht).2
  refine ⟨fun t ht => ⟨hJ ht, htT ht.2⟩,
    heJ.mono (fun k hk t ht => ⟨hk ht, htT ht.2⟩), E, hE, ?_, hvol, ?_⟩
  · filter_upwards [hgood] with k hk
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have hh := hk.1 ⟨ht.1, ht.2.1⟩
      exact ⟨⟨⟨hh.1.1, htT ht.1.2⟩, hh.1.2⟩, hh.2⟩
    · ext t
      constructor
      · intro ht
        have hh := hk.2.1 ▸ (show t ∈ (I (some k) ∩ (A ∩ Icc a b)) \ E k from
          ⟨⟨ht.1.1.1, ht.1.2⟩, ht.2⟩)
        exact ⟨⟨⟨hh.1.1, ht.1.1.2⟩, hh.1.2⟩, hh.2⟩
      · intro ht
        have hh := hk.2.1.symm ▸ (show t ∈ (I none ∩ (A ∩ Icc a b)) \ E k from
          ⟨⟨ht.1.1.1, ht.1.2⟩, ht.2⟩)
        exact ⟨⟨⟨hh.1.1, ht.1.1.2⟩, hh.1.2⟩, hh.2⟩
    · intro t ht
      exact hk.2.2 ⟨⟨ht.1.1.1, ht.1.2⟩, ht.2⟩
  · intro ε hε
    filter_upwards [hw ε hε] with k hk
    intro t hn hnone hc htE
    have hh := hk t hn.1 hnone.1 hc htE
    have he (o : Option ℕ) (hs : t ∈ I o) :
        (fullConjugate (fun o => (F o).conjugateHeatKernelOfGreatest (hT o) (x o)) o).probability
          ⟨t, hs⟩ = (F o).kernelProbability ⟨t, hs⟩ ⟨T, (hT o).1⟩ ((hT o).2 hs) (x o) :=
      Subtype.ext ((F o).conjugateHeatKernelOfGreatest_probability (hT o) (x o) ⟨t, hs⟩)
    rw [he (some k) hn.1, he none hnone.1] at hh
    exact hh
end Bamler.MetricFlow.Correspondence
