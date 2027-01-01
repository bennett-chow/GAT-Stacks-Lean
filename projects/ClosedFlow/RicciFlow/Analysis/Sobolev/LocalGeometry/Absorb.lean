/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.LocalGeometry.Coefficient

/-! # Absorbing the finite-time Sobolev mass coefficient -/
noncomputable section
namespace RicciFlow.Analysis.Sobolev

/-- One dimension-only constant controls both the multiplicative coefficient
and the curvature exponential in the local Sobolev inequality. -/
def localSobolevConstant (n d : ℕ) : ℝ := 6 * localSobolevBaseConstant n d + 5 * n + 3

theorem localSobolevConstant_pos (n d : ℕ) : 0 < localSobolevConstant n d := by
  unfold localSobolevConstant
  have := localSobolevBaseConstant_pos n d
  positivity

/-- A quadratic curvature mass term is absorbed by a linear curvature
exponential, with the original radius and volume factors left untouched. -/
theorem sobolev_quadratic_mass_absorption {A β C s R E F : ℝ}
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hR : 0 ≤ R) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hCA : 6 * A ≤ C) (hCβ : β + 2 ≤ C) :
    A * Real.exp (β * s) * R * (E + (8 * (1 + s ^ 2) / 3) * F) ≤
      C * Real.exp (C * s) * R * (E + F) := by
  have hse : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have h1 : 1 ≤ Real.exp (2 * s) := Real.one_le_exp_iff.mpr (by positivity)
  have hsq : s ^ 2 ≤ Real.exp (2 * s) := by
    have hh := mul_self_le_mul_self hs hse
    simpa only [← Real.exp_add, ← two_mul, pow_two] using hh
  have hmass : 8 * (1 + s ^ 2) / 3 ≤ 6 * Real.exp (2 * s) := by nlinarith
  have henergy : E + (8 * (1 + s ^ 2) / 3) * F ≤
      (6 * Real.exp (2 * s)) * (E + F) := by
    nlinarith [mul_le_mul_of_nonneg_right hmass hF,
      mul_le_mul_of_nonneg_right h1 hE]
  have hexp : Real.exp ((β + 2) * s) ≤ Real.exp (C * s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCβ hs)
  calc
    _ ≤ A * Real.exp (β * s) * R * ((6 * Real.exp (2 * s)) * (E + F)) :=
      mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = (6 * A) * Real.exp ((β + 2) * s) * R * (E + F) := by
      rw [add_mul, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hCA hexp (Real.exp_pos _).le
        (by linarith)) hR) (add_nonneg hE hF)

/-- The chosen explicit dimensional constant meets both absorption bounds. -/
theorem localSobolevConstant_bounds (n d : ℕ) (hd : 2 < d) :
    6 * localSobolevBaseConstant n d ≤ localSobolevConstant n d ∧
      5 * ((n : ℝ) - 1) / d + 2 ≤ localSobolevConstant n d := by
  have hA := localSobolevBaseConstant_pos n d
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  have hb : 5 * ((n : ℝ) - 1) / d ≤ 5 * n := by
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < d)).mpr
    nlinarith
  unfold localSobolevConstant
  constructor <;> linarith

end RicciFlow.Analysis.Sobolev
