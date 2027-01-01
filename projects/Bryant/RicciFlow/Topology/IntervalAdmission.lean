/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.Real.Lemmas
/-! # Moving times in domains admitting every compact limit interval -/

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace Set
/-- Compact-interval admission transfers moving times with a strict interior
margin into the actual source domains. No flow, measure, or retained time is
needed for this purely order-topological fact. -/
theorem eventually_sub_mem_of_compact_interval_admission
    {I : Option ℕ → Set ℝ} (hTimes : (I none).OrdConnected)
    (hadmit : ∀ a b, Icc a b ⊆ I none → ∀ᶠ n in atTop, Icc a b ⊆ I (some n))
    {t : ℕ → ℝ} {T M m : ℝ} (ht : Tendsto t atTop (𝓝 T))
    (hT : T ∈ I none) (hbase : T - M ∈ I none)
    (hm : 0 < m) (hmM : m < M) :
    ∀ᶠ n in atTop, t n - m ∈ I (some n) := by
  have hwin : Icc (T - M) T ⊆ I none :=
    fun _ hs => hTimes.out hbase hT hs
  have hleft := (ht.sub_const m).eventually_const_lt
    (sub_lt_sub_left hmM T)
  have hright := (ht.sub_const m).eventually_lt_const (sub_lt_self T hm)
  filter_upwards [hadmit (T - M) T hwin, hleft, hright] with n hn hl hr
  exact hn ⟨hl.le, hr.le⟩

end Set
