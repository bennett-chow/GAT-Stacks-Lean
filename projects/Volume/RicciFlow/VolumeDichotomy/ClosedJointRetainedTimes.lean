/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact

/-! # A single subsequence retaining every pair of times in a conull set -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- A single subsequence and a single null exceptional set serve every pair of
good times. Both times are retained together in the same native comparison. -/
theorem exists_subsequence_retaining_every_good_time_pair
    {I : Option ℕ → Set ℝ} {A J : Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hI : (I none).OrdConnected) (h : ConvergesWithinOnCompacts P C J) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ Z : Set ℝ, volume Z = 0 ∧
      ∀ s ∈ I none \ Z, ∀ t ∈ I none \ Z,
        ConvergesWithinOnCompacts (fun o => P (o.map κ)) (C.reindex (Option.map κ)) {s,t} := by
  obtain ⟨κ,hκ,E,anti,_,_,null,_,retained,_⟩ := h.exists_subsequence_timewise hI
  refine ⟨κ,hκ,⋂ n, E n,null,?_⟩
  intro s hs t ht
  obtain ⟨i,hi⟩ := not_forall.mp (fun hall => hs.2 (mem_iInter.mpr hall))
  obtain ⟨j,hj⟩ := not_forall.mp (fun hall => ht.2 (mem_iInter.mpr hall))
  apply ConvergesWithinOnCompacts.mono (retained (max i j))
  refine insert_subset_iff.mpr ⟨⟨hs.1,fun hex => hi (anti (le_max_left i j) hex)⟩,?_⟩
  exact singleton_subset_iff.mpr ⟨ht.1,fun hex => hj (anti (le_max_right i j) hex)⟩

end RicciFlow.VolumeDichotomy
