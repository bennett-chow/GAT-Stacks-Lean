/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Explicit time weights for Hamilton estimates with a potential -/
noncomputable section
namespace RicciFlow.Analysis.Parabolic

/-- A nonsingular time weight, vanishing at the start of a translated slab. -/
def hamiltonTimeWeight (C s : ℝ) : ℝ := s * Real.exp (-C * s)

theorem hasDerivAt_hamiltonTimeWeight (C s : ℝ) :
    HasDerivAt (hamiltonTimeWeight C)
      (Real.exp (-C * s) - C * hamiltonTimeWeight C s) s := by
  convert (hasDerivAt_id s).mul (((hasDerivAt_id s).const_mul (-C)).exp) using 1
  · rfl
  · dsimp [hamiltonTimeWeight]
    ring

/-- The derivative of the time weight absorbs the information reaction term. -/
theorem hamiltonTimeWeight_bounds {C s T : ℝ} (hC : 0 ≤ C)
    (hs : 0 ≤ s) (hsT : s ≤ T) :
    0 ≤ hamiltonTimeWeight C s ∧ hamiltonTimeWeight C s ≤ T ∧
      deriv (hamiltonTimeWeight C) s + C * hamiltonTimeWeight C s ≤ 1 := by
  have he : Real.exp (-C * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  refine ⟨mul_nonneg hs (Real.exp_pos _).le, ?_, ?_⟩
  · exact (mul_le_of_le_one_right hs he).trans hsT
  · rw [(hasDerivAt_hamiltonTimeWeight C s).deriv]
    linarith

/-- Removing the time weight gives a constant uniform on every shorter slab. -/
theorem hamilton_estimate_of_weighted_bound {C G Q T s E S u : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hQ : 0 ≤ Q) (hs : 0 ≤ s) (hsT : s ≤ T)
    (hS : 0 ≤ S) (hu : 0 ≤ u)
    (h : hamiltonTimeWeight C s * E ≤ S + (1 + (Q + G * T) * s) * u) :
    s * E ≤ Real.exp (C * T) * (1 + (Q + G * T) * T) * (S + u) := by
  have hT : 0 ≤ T := hs.trans hsT
  have hk : 0 ≤ Q + G * T := by positivity
  have ha : 1 ≤ 1 + (Q + G * T) * T := by nlinarith [mul_nonneg hk hT]
  have hst : 1 + (Q + G * T) * s ≤ 1 + (Q + G * T) * T := by nlinarith
  have hr : S + (1 + (Q + G * T) * s) * u ≤
      (1 + (Q + G * T) * T) * (S + u) := by nlinarith
  have hexp : Real.exp (C * s) ≤ Real.exp (C * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsT hC)
  have hh := mul_le_mul_of_nonneg_left (h.trans hr) (Real.exp_pos (C * s)).le
  have hc : Real.exp (C * s) * hamiltonTimeWeight C s = s := by
    unfold hamiltonTimeWeight
    rw [← mul_assoc, mul_comm (Real.exp (C * s)) s, mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  rw [← mul_assoc, hc] at hh
  exact hh.trans (by
    have h0 : 0 ≤ (1 + (Q + G * T) * T) * (S + u) := by positivity
    calc
      Real.exp (C * s) * ((1 + (Q + G * T) * T) * (S + u)) ≤
          Real.exp (C * T) * ((1 + (Q + G * T) * T) * (S + u)) :=
        mul_le_mul_of_nonneg_right hexp h0
      _ = _ := by ring)

end RicciFlow.Analysis.Parabolic
