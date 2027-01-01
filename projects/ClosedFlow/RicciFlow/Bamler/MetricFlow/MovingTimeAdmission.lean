/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Topology.IntervalAdmission

/-! # Admission of moving interior times in convergent full-time source pairs -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace Bamler.MetricFlowPair
universe u v
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- A moving time strictly inside a fixed admitted past interval eventually
belongs to every source's actual time set, when its ambient times are all actual.
The limit time need not belong to the retained set of the correspondence. -/
theorem ConvergesWithinOnCompacts.eventually_sub_mem_times_of_full_times
    (hconv : ConvergesWithinOnCompacts P C J)
    (hTimes : (P none).times.OrdConnected)
    (hfull : ∀ n, I (some n) ⊆ (P (some n)).times)
    {t : ℕ → ℝ} {T M m : ℝ} (ht : Tendsto t atTop (𝓝 T))
    (hT : T ∈ (P none).times) (hbase : T - M ∈ (P none).times)
    (hm : 0 < m) (hmM : m < M) :
    ∀ᶠ n in atTop, t n - m ∈ (P (some n)).times := by
  exact Set.eventually_sub_mem_of_compact_interval_admission
    (I := fun o => (P o).times) hTimes
    (fun a b hab => ((hconv a b (fun t ht => (P none).subset (hab ht))).2.1).mono
      (fun n hn t ht => hfull n (hn.1 ht))) ht hT hbase hm hmM

end Bamler.MetricFlowPair
