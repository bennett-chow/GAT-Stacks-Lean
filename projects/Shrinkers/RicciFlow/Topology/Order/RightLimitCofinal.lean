/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Order.RightLimitClosure
/-! # Original times are cofinal in their right-limit closure -/
open Set
namespace Set
/-- Every right-limit time has an original time at or after it. -/
theorem exists_ge_of_mem_rightLimitClosure {I : Set ℝ} {s : ℝ}
    (hs : s ∈ rightLimitClosure I) : ∃ t : I, s ≤ t := by
  obtain ⟨t,ht,hst,_⟩ := mem_rightLimitClosure_iff.mp hs 1 zero_lt_one
  exact ⟨⟨t,ht⟩,hst⟩
end Set
