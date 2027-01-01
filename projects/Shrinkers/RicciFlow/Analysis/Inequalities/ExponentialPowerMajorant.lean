/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-! # Real power majorants from positive exponential weights -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace Real

/-- A positive exponential weight controls every finite nonnegative real power
on any lower-bounded half-line. The lower bound parameter may be signed. -/
theorem exists_abs_rpow_le_mul_exp_of_lower_bound (p α B : ℝ) (hp : 0 ≤ p) (hα : 0 < α) :
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, -B ≤ x → |x| ^ p ≤ C * Real.exp (α * x) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p α hα
  obtain ⟨A, hA⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  let L := max (-B) (max 0 A)
  let F := fun x : ℝ => |x| ^ p * exp (-α * x)
  have hc : Continuous F :=
    ((continuous_rpow_const hp).comp continuous_abs).mul
      (continuous_exp.comp (continuous_const.mul continuous_id))
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_max_left (-B) (max 0 A))) hc.continuousOn
  refine ⟨max 1 (F z), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx
  have hb : F x ≤ max 1 (F z) := by
    by_cases hxl : x ≤ L
    · exact (hmax ⟨hx, hxl⟩).trans (le_max_right _ _)
    · have hL : L < x := lt_of_not_ge hxl
      have hAx : A ≤ x := (le_max_right 0 A).trans ((le_max_right _ _).trans hL.le)
      have hx0 : 0 ≤ x := (le_max_left 0 A).trans ((le_max_right _ _).trans hL.le)
      have hh : F x ≤ 1 := by
        simpa only [F, abs_of_nonneg hx0] using (hA x hAx).le
      exact hh.trans (le_max_left _ _)
  have hh := mul_le_mul_of_nonneg_right hb (exp_pos (α * x)).le
  simpa only [F, neg_mul, exp_neg, mul_assoc, inv_mul_cancel₀ (exp_ne_zero _), mul_one]
    using hh

end Real
