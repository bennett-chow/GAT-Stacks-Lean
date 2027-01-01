/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Euclidean.SharpLogSobolev
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Compact Lipschitz cutoffs and entropy domination in Euclidean space -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RicciFlow.Analysis.Euclidean
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- A unit Lipschitz cutoff equal to one on the radius-R ball and zero beyond radius R+1. -/
def radialEntropyCutoff (R : ℕ) (x : E) : ℝ := min 1 (max 0 ((R : ℝ)+1-‖x‖))

theorem radialEntropyCutoff_mem (R : ℕ) (x : E) : radialEntropyCutoff R x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem radialEntropyCutoff_lipschitz (R : ℕ) :
    LipschitzWith 1 (radialEntropyCutoff (n := n) R) := by
  have hl : LipschitzWith 1 (fun x : E => (R : ℝ)+1-‖x‖) := by
    apply LipschitzWith.mk_one
    intro x y
    simpa only [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm] using
      (show |‖x‖ - ‖y‖| ≤ dist x y by simpa only [dist_zero_right] using abs_dist_sub_le x y 0)
  exact (hl.const_max 0).const_min 1

theorem radialEntropyCutoff_compact (R : ℕ) :
    HasCompactSupport (radialEntropyCutoff (n := n) R) := by
  apply HasCompactSupport.intro (K := closedBall (0 : E) ((R : ℝ)+1)) (isCompact_closedBall _ _)
  intro x hx
  have h : (R : ℝ) + 1 < ‖x‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hx
  simp only [radialEntropyCutoff,max_eq_left (sub_nonpos.mpr h.le),min_eq_right zero_le_one]

/-- At every fixed point the cutoffs are eventually identically one on a neighborhood. -/
theorem eventually_radialEntropyCutoff_one (x : E) :
    ∀ᶠ R : ℕ in atTop, radialEntropyCutoff R =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
  filter_upwards [eventually_gt_atTop ⌈‖x‖⌉₊] with R hR
  have h : ‖x‖ < (R : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hR)
  filter_upwards [continuous_norm.continuousAt.eventually_lt_const h] with y hy
  have h1 : (1:ℝ) ≤ (R : ℝ) + 1 - ‖y‖ := by linarith
  exact min_eq_left (h1.trans (le_max_right _ _))

/-- A single integrable envelope suffices for the signed entropy of every bounded cutoff. -/
theorem abs_cutoff_sq_mul_log_le (x c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    |(c*x)^2 * Real.log ((c*x)^2)| ≤ |x^2 * Real.log (x^2)| + x^2 := by
  by_cases h₁ : c = 0
  · simp only [h₁,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      Real.log_zero,abs_zero]
    positivity
  by_cases h₂ : x = 0
  · simp [h₂]
  have hc2 : c^2 ≤ 1 := by nlinarith [hc.1,hc.2,mul_nonneg hc.1 (sub_nonneg.mpr hc.2)]
  have hlog := Real.mul_log_nonpos (sq_nonneg c) hc2
  have hlow := Real.negMulLog_le_one_sub_self (sq_nonneg c)
  rw [Real.negMulLog_eq_neg] at hlow
  have hh : |c^2 * Real.log (c^2)| ≤ 1 := by
    rw [abs_of_nonpos hlog]
    linarith [sq_nonneg c]
  have heq : (c*x)^2 * Real.log ((c*x)^2) =
      c^2 * (x^2 * Real.log (x^2)) + x^2 * (c^2 * Real.log (c^2)) := by
    rw [mul_pow,Real.log_mul (pow_ne_zero _ h₁) (pow_ne_zero _ h₂)]
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  rw [abs_mul (c^2),abs_mul (x^2) (c^2 * Real.log (c^2)),
    abs_of_nonneg (sq_nonneg c),abs_of_nonneg (sq_nonneg x)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hc2)
    (mul_le_of_le_one_right (sq_nonneg x) hh)

end RicciFlow.Analysis.Euclidean
