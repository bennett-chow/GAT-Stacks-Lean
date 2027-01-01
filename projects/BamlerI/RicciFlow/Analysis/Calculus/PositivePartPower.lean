/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith

/-! # C1 positive-part powers at the zero level -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Real
/-- The positive-part real power is differentiable for every real exponent greater than one,
including at its zero level. -/
lemma hasDerivAt_posPart_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun z : ℝ => (max z 0) ^ p)
      (p * (max x 0) ^ (p - 1)) x := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hne (y : ℝ) (hy : y ≠ 0) :
      HasDerivAt (fun z : ℝ => (max z 0) ^ p)
        (p * (max y 0) ^ (p - 1)) y := by
    rcases lt_or_gt_of_ne hy with hyneg | hypos
    · have hd := hasDerivAt_const y (0 : ℝ)
      have he : (fun z : ℝ => (max z 0) ^ p) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [isOpen_Iio.mem_nhds hyneg] with z hz
        simp [max_eq_right (show z ≤ 0 from le_of_lt hz), Real.zero_rpow hp0.ne']
      simpa [max_eq_right hyneg.le, Real.zero_rpow hp1.ne'] using
        hd.congr_of_eventuallyEq he
    · have hd := Real.hasDerivAt_rpow_const (p := p) (Or.inl hypos.ne')
      have he : (fun z : ℝ => (max z 0) ^ p) =ᶠ[𝓝 y] (fun z => z ^ p) := by
        filter_upwards [isOpen_Ioi.mem_nhds hypos] with z hz
        simp [max_eq_left (show 0 ≤ z from le_of_lt hz)]
      simpa [max_eq_left hypos.le] using hd.congr_of_eventuallyEq he
  by_cases hx : x = 0
  · subst x
    exact hasDerivAt_of_hasDerivAt_of_ne hne
      ((continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hp0.le)).continuousAt
      (continuous_const.mul
        ((continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hp1.le))).continuousAt
  · exact hne x hx

/-- Positive-part powers with exponent greater than one are C1. -/
lemma contDiff_posPart_rpow {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun z : ℝ => (max z 0) ^ p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_posPart_rpow hp x).differentiableAt, ?_⟩
  have hd : deriv (fun z : ℝ => (max z 0) ^ p) =
      (fun x => p * (max x 0) ^ (p - 1)) := by
    funext x
    exact (hasDerivAt_posPart_rpow hp x).deriv
  rw [hd]
  exact continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const (fun _ => Or.inr (by linarith)))
end Real
