/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # A relative derivative bound from actual two-sided exponential comparison -/

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace Real

private theorem exp_sub_one_le_of_le_one {C d : ℝ} (hC : 0 ≤ C)
    (hd : d ∈ Icc (0 : ℝ) 1) :
    exp (C * d) - 1 ≤ C * exp C * d := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(C * d))) (exp_pos (C * d)).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  have he : exp (C * d) ≤ exp C := exp_le_exp.mpr (by nlinarith [hd.2])
  calc
    exp (C * d) - 1 ≤ C * d * exp (C * d) := by linarith
    _ ≤ C * d * exp C := mul_le_mul_of_nonneg_left he (mul_nonneg hC hd.1)
    _ = C * exp C * d := by ring

/-- A differentiable nonnegative quantity with local two-sided exponential
comparison has a derivative bounded by a fixed multiple of its value, including
at zeros. The comparison concerns the actual function; no logarithm at zero is used. -/
theorem abs_deriv_le_mul_of_exp_comparison {f : ℝ → ℝ} {t f' C : ℝ}
    (hf : HasDerivAt f f' t) (hC : 0 ≤ C) (hft : 0 ≤ f t)
    (hcomp : ∀ᶠ u in 𝓝 t,
      0 ≤ f u ∧ f u ≤ exp (C * |u - t|) * f t ∧
        f t ≤ exp (C * |u - t|) * f u) :
    |f'| ≤ (C * exp C ^ 2) * f t := by
  have hB : 1 ≤ exp C := one_le_exp_iff.mpr hC
  have hconst : 0 ≤ (C * exp C ^ 2) * f t :=
    mul_nonneg (mul_nonneg hC (sq_nonneg _)) hft
  rw [← Real.norm_eq_abs]
  apply hf.le_of_lip' hconst
  filter_upwards [hcomp, Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1)] with u hu hud
  have hd : |u - t| ∈ Icc (0 : ℝ) 1 :=
    ⟨abs_nonneg _, (by simpa only [Metric.mem_ball, Real.dist_eq] using hud.le)⟩
  have he : exp (C * |u - t|) ≤ exp C := exp_le_exp.mpr (by nlinarith [hd.2])
  have huf : f u ≤ exp C * f t := hu.2.1.trans (mul_le_mul_of_nonneg_right he hft)
  have htf : f t ≤ exp C * f t := by nlinarith
  have hx := exp_sub_one_le_of_le_one hC hd
  have hA : 0 ≤ C * exp C * |u - t| :=
    mul_nonneg (mul_nonneg hC (exp_pos _).le) hd.1
  have hstep {a b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ exp C * f t)
      (hab : a ≤ exp (C * |u - t|) * b) :
      a - b ≤ ((C * exp C ^ 2) * f t) * |u - t| := by
    calc
      a - b ≤ (exp (C * |u - t|) - 1) * b := by nlinarith
      _ ≤ (C * exp C * |u - t|) * b := mul_le_mul_of_nonneg_right hx hb
      _ ≤ (C * exp C * |u - t|) * (exp C * f t) :=
        mul_le_mul_of_nonneg_left hb' hA
      _ = ((C * exp C ^ 2) * f t) * |u - t| := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hstep hu.1 huf hu.2.2], hstep hft htf hu.2.1⟩

end Real
