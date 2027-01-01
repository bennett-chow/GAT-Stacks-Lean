/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateFlowTimewise
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin

/-! # Strict convergence of distinguished probabilities at retained times

The compact-window definition already controls a retained singleton time.
Journal Lemma 6.9 and the retained-time kernel estimate give strict convergence
of the original distinguished probabilities, with no moment or concentration
hypothesis and no interval restriction on the ambient limit domain.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlowPair

/-- At a retained time embedded in every flow, compact convergence of the pairs
implies strict convergence of their original distinguished probabilities. -/
theorem ConvergesWithinOnCompacts.strictlyConvergesWithin_probability
    {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithinOnCompacts P C J)
    {T : ℝ} (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J) :
    C.StrictlyConvergesWithin hT
      (fun o => (P o).conjugate.probability ⟨T, C.subset_domain o (hT o)⟩) := by
  have hwin : Icc T T ⊆ (P none).times := by
    intro t ht
    have htT : t = T := le_antisymm ht.2 ht.1
    exact htT.symm ▸ C.subset_domain none (hT none)
  have hflow := h.conjugateFlowConvergesWithinOnCompacts T T hwin
  have hW := (hflow.eventually_wassersteinOnePrimal_le ⟨hTJ, le_rfl, le_rfl⟩).2
  refine tendsto_order.mpr ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  filter_upwards [hW δ hδ] with n hn
  exact (hn (C.subset_domain (some n) (hT (some n))) (C.subset_domain none (hT none))
    ⟨⟨hT (some n), C.subset_ambient (some n) (hT (some n)), le_rfl, le_rfl⟩,
      ⟨hT none, C.subset_ambient none (hT none), le_rfl, le_rfl⟩⟩).trans_lt hδε

end Bamler.MetricFlowPair
