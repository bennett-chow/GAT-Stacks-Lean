/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Exponential growth with continuity, but no derivative, at either endpoint -/
open Set
namespace RicciFlow.Analysis.ODE

/-- An upper differential bound only on the open interval controls the actual
closed-interval endpoint values. No initial derivative or sign of the function
or growth constant is required. -/
theorem le_exp_mul_of_hasDerivAt_le {f : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d t ∧ d ≤ C * f t) :
    f b ≤ Real.exp (C * (b - a)) * f a := by
  let F := fun t => Real.exp (-C * t) * f t
  have hF (t : ℝ) (ht : t ∈ Ioo a b) :
      ∃ d : ℝ, HasDerivAt F d t ∧ d ≤ 0 := by
    obtain ⟨d, hdt, hle⟩ := hd t ht
    refine ⟨_, (((hasDerivAt_id t).const_mul (-C)).exp).mul hdt, ?_⟩
    have h := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-C * t)).le
    dsimp
    nlinarith only [h]
  have hFc : ContinuousOn F (Icc a b) := by
    exact (((Real.continuous_exp.comp
      ((continuous_const (y := -C)).mul continuous_id)).continuousOn).mul hc).congr
      (fun _ _ => rfl)
  have hmono : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (f := F) (convex_Icc a b) hFc
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, _⟩ := hF t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, hle⟩ := hF t ht
      rwa [hd.deriv]
  have hh := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hm := mul_le_mul_of_nonneg_left hh (Real.exp_pos (C * b)).le
  dsimp only [F] at hm
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add] at hm
  have hzero : C * b + -C * b = 0 := by ring
  have hdiff : C * b + -C * a = C * (b - a) := by ring
  simpa only [hzero, hdiff, Real.exp_zero, one_mul] using hm

end RicciFlow.Analysis.ODE
