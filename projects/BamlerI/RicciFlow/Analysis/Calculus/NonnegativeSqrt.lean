/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sharp square-root bounds for nonnegative functions

Capped Taylor estimates and positive regularization retain the zero set.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace DifferentialGeometry.Analysis
lemma quadratic_upper_of_deriv2_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {x y L : ℝ} (hL : ∀ z ∈ uIoo x y, deriv (deriv f) z ≤ L) :
    f y ≤ f x + deriv f x * (y - x) + L / 2 * (y - x) ^ 2 := by
  by_cases hxy : x = y
  · subst y; simp
  obtain ⟨z, hz, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    hxy hf.contDiffOn
  have hu := uniqueDiffOn_uIcc hxy
  have hd : derivWithin f (uIcc x y) x = deriv f x :=
    (hf.differentiable (by norm_num) x).derivWithin (hu x (left_mem_uIcc))
  simp only [taylorWithinEval_succ, taylor_within_zero_eval,
    iteratedDeriv_succ, iteratedDeriv_zero] at heq
  norm_num [iteratedDerivWithin_one] at heq
  rw [hd] at heq
  have hb := mul_le_mul_of_nonneg_right (hL z hz) (sq_nonneg (y - x))
  nlinarith


lemma sq_le_of_nonneg_quadratic_on {A d L r N : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hA : A ≤ N) (hcap : 2 * N < L * r ^ 2)
    (hquad : ∀ h ∈ Icc (-r) r, 0 ≤ A + d * h + L / 2 * h ^ 2) : d ^ 2 ≤ 2 * L * A := by
  have hneg := hquad (-r) ⟨le_rfl, by linarith⟩
  have hpos := hquad r ⟨by linarith, le_rfl⟩
  have hlow : -L * r < d := by
    by_contra hh
    have := mul_le_mul_of_nonneg_right (le_of_not_gt hh) hr.le
    nlinarith
  have hupp : d < L * r := by
    by_contra hh
    have := mul_le_mul_of_nonneg_right (le_of_not_gt hh) hr.le
    nlinarith
  have hmem : -d / L ∈ Icc (-r) r := by
    constructor
    · apply (le_div_iff₀ hL).mpr; nlinarith
    · apply (div_le_iff₀ hL).mpr; nlinarith
  have hq := mul_nonneg (hquad (-d / L) hmem) hL.le
  field_simp at hq
  nlinarith

lemma deriv_sq_le_of_nonneg_of_deriv2_le {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {x L r N : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hN : f x ≤ N) (hcap : 2 * N < L * r ^ 2)
    (hnonneg : ∀ y ∈ Icc (x - r) (x + r), 0 ≤ f y)
    (hsecond : ∀ y ∈ Icc (x - r) (x + r), deriv (deriv f) y ≤ L) :
    (deriv f x) ^ 2 ≤ 2 * L * f x := by
  apply sq_le_of_nonneg_quadratic_on hL hr hN hcap
  intro h hh
  have hm : x + h ∈ Icc (x - r) (x + r) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have ht := quadratic_upper_of_deriv2_le hf (x := x) (y := x + h) (L := L) (by
    intro y hy
    apply hsecond y
    have hsub : uIcc x (x + h) ⊆ Icc (x - r) (x + r) :=
      uIcc_subset_Icc ⟨by linarith, by linarith⟩ hm
    exact hsub (Ioo_subset_Icc_self hy))
  have := hnonneg (x + h) hm
  simpa only [add_sub_cancel_left] using this.trans ht


lemma abs_sqrt_sub_le_of_deriv_sq_le {f : ℝ → ℝ} {a b L : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hf : Differentiable ℝ f)
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hbound : ∀ t ∈ Icc a b, (deriv f t) ^ 2 ≤ 2 * L * f t) :
    |Real.sqrt (f b) - Real.sqrt (f a)| ≤ Real.sqrt (L / 2) * (b - a) := by
  have hreg (δ : ℝ) (hδ : 0 < δ) :
      |Real.sqrt (f b + δ) - Real.sqrt (f a + δ)| ≤ Real.sqrt (L / 2) * (b - a) := by
    have hp t (ht : t ∈ Icc a b) : 0 < f t + δ := by linarith [hnonneg t ht]
    have hd t (ht : t ∈ Icc a b) : HasDerivAt (fun s => Real.sqrt (f s + δ))
        (deriv f t / (2 * Real.sqrt (f t + δ))) t :=
      ((hf t).hasDerivAt.add_const δ).sqrt (hp t ht).ne'
    have hb t (ht : t ∈ Icc a b) :
        ‖deriv f t / (2 * Real.sqrt (f t + δ))‖ ≤ Real.sqrt (L / 2) := by
      have hsp : 0 < Real.sqrt (f t + δ) := Real.sqrt_pos.mpr (hp t ht)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (f t + δ))]
      apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (f t + δ))).mpr
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ L / 2),
        Real.sq_sqrt (hp t ht).le]
      have := mul_nonneg hL hδ.le
      nlinarith [hbound t ht]
    simpa only [Real.norm_eq_abs] using
      norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (hd t ht).hasDerivWithinAt)
        (fun t ht => hb t (Ico_subset_Icc_self ht)) b (right_mem_Icc.mpr hab)
  have hlim : Tendsto (fun δ : ℝ => |Real.sqrt (f b + δ) - Real.sqrt (f a + δ)|)
      (𝓝[>] 0) (𝓝 |Real.sqrt (f b) - Real.sqrt (f a)|) := by
    have hc : Continuous (fun δ : ℝ => |Real.sqrt (f b + δ) - Real.sqrt (f a + δ)|) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hreg δ hδ
end DifferentialGeometry.Analysis
