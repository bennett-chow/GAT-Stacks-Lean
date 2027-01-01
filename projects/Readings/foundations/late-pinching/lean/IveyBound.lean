/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
For the scalar Hamilton–Ivey inequality alone, characterize the ages forcing
a non-strict upper bound on the negative part of the doubled least eigenvalue.
No assertion of geometric sharpness is made.
-/

open Filter Topology
namespace RicciFlow.IveyBound

-- BEGIN READER strict
theorem strict_exclusion {a B ε y : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (he : 0 < ε)
    (hage : Real.exp (3 + B / ε) / ε ≤ a) (hy : ε < y) :
    B < y * (Real.log (a * y) - 3) := by
  have hy' : 0 < y := he.trans hy
  have h : Real.exp (3 + B / ε) < a * y :=
    ((div_le_iff₀ he).mp hage).trans_lt (mul_lt_mul_of_pos_left hy ha)
  have hlog := (Real.lt_log_iff_exp_lt (mul_pos ha hy')).mpr h
  have hdiv : B / y ≤ B / ε := div_le_div_of_nonneg_left hB he hy.le
  rw [mul_comm, ← div_lt_iff₀ hy']
  linarith
-- END READER strict

-- BEGIN READER exact
theorem age_criterion {a B ε : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (he : 0 < ε) :
    (∀ y : ℝ, 0 < y → y * (Real.log (a * y) - 3) ≤ B → y ≤ ε) ↔
      Real.exp (3 + B / ε) / ε ≤ a := by
  constructor
  · intro h
    by_contra! hsmall
    have harg := (lt_div_iff₀ he).mp hsmall
    have hlog := (Real.log_lt_iff_lt_exp (mul_pos ha he)).mpr harg
    have hε : ε * (Real.log (a * ε) - 3) < B := by
      rw [mul_comm, ← lt_div_iff₀ he]
      linarith
    have hc : ContinuousAt (fun y : ℝ => y * (Real.log (a * y) - 3)) ε :=
      continuousAt_id.mul (((continuousAt_const.mul continuousAt_id).log
        (mul_pos ha he).ne').sub continuousAt_const)
    have hright : ∀ᶠ y in 𝓝[>] ε, y * (Real.log (a * y) - 3) < B :=
      hc.continuousWithinAt.eventually (gt_mem_nhds hε)
    have hgt : ∀ᶠ y in 𝓝[>] ε, ε < y := self_mem_nhdsWithin
    obtain ⟨y, hy, hlt⟩ := (hgt.and hright).exists
    exact (not_lt.mpr (h y (he.trans hy) hlt.le)) hy
  · intro h y _ hpin
    exact le_of_not_gt fun hy => (strict_exclusion ha hB he h hy).not_ge hpin
-- END READER exact

end RicciFlow.IveyBound
