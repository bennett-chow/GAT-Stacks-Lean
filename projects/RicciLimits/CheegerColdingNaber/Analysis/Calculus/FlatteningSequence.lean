/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-! Smooth normal contractions approximating the identity and flat at zero. -/
noncomputable section
open Set Filter
open scoped Topology NNReal ContDiff

/-- Smooth normal contractions approach the identity, while their derivatives
vanish at zero and approach one at every other real point. -/
theorem Real.exists_smooth_contractions_flat_at_zero :
    ∃ ψ : ℕ → ℝ → ℝ, (∀ n, LipschitzWith 1 (ψ n)) ∧
      (∀ n, ψ n 0 = 0) ∧ (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
      (∀ t, Tendsto (fun n => ψ n t) atTop (𝓝 t)) ∧
      (∀ t, Tendsto (fun n => deriv (ψ n) t) atTop (𝓝 (if t = 0 then 0 else 1))) ∧
      (∀ n, deriv (ψ n) 0 = 0) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ψ (n : ℕ) (t : ℝ) : ℝ := t - ε n * Real.arctan (t / ε n)
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (ψ n)
      (1 - (ε n) ^ 2 / ((ε n) ^ 2 + t ^ 2)) t := by
    have h := (hasDerivAt_id t).sub
      ((((hasDerivAt_id t).div_const (ε n)).arctan).const_mul (ε n))
    change HasDerivAt (ψ n)
      (1 - ε n * (1 / (1 + (t / ε n) ^ 2) * (1 / ε n))) t at h
    convert h using 1
    field_simp [ne_of_gt (hε n), ne_of_gt (add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (hε n)) (sq_nonneg t)),
      ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (t / ε n)))]
  have hderiv (n : ℕ) (t : ℝ) : deriv (ψ n) t =
      1 - (ε n) ^ 2 / ((ε n) ^ 2 + t ^ 2) := (hd n t).deriv
  have hbound (n : ℕ) (t : ℝ) : deriv (ψ n) t ∈ Icc (0 : ℝ) 1 := by
    rw [hderiv]
    have hden : 0 < (ε n) ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (hε n)) (sq_nonneg t)
    constructor
    · have hfrac : (ε n) ^ 2 / ((ε n) ^ 2 + t ^ 2) ≤ 1 :=
        (div_le_one hden).mpr (le_add_of_nonneg_right (sq_nonneg t))
      linarith
    · exact sub_le_self _ (div_nonneg (sq_nonneg _) hden.le)
  have hlip (n : ℕ) : LipschitzWith 1 (ψ n) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hd n t).differentiableAt)
    intro t
    have hb := hbound n t
    change ‖deriv (ψ n) t‖ ≤ (1 : ℝ)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  refine ⟨ψ, hlip, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simp only [ψ, zero_div, Real.arctan_zero, mul_zero, sub_zero]
  · intro n
    exact contDiff_id.sub (contDiff_const.mul
      ((Real.contDiff_arctan).comp (contDiff_id.div_const (ε n))))
  · intro t
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hb (n : ℕ) : ‖ψ n t - t‖ ≤ ε n * (Real.pi / 2) := by
      have ha : |Real.arctan (t / ε n)| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      simp only [ψ, sub_sub_cancel_left, norm_neg, norm_mul, Real.norm_eq_abs,
        abs_of_pos (hε n)]
      exact mul_le_mul_of_nonneg_left ha (hε n).le
    have ht : Tendsto (fun n => ε n * (Real.pi / 2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hεlim.mul_const (Real.pi / 2)
    exact squeeze_zero (fun _ => norm_nonneg _) hb ht
  · intro t
    by_cases ht : t = 0
    · subst t
      have he (n : ℕ) : deriv (ψ n) 0 = 0 := by
        rw [hderiv]
        simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero,
          div_self (ne_of_gt (sq_pos_of_pos (hε n))), sub_self]
      simpa only [he, ite_true] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · have hratio := (hεlim.pow 2).div ((hεlim.pow 2).add_const (t ^ 2))
        (by simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_add] using pow_ne_zero 2 ht)
      have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
      simpa only [hderiv, ht, ite_false, zero_pow (by norm_num : 2 ≠ 0),
        zero_add, zero_div, sub_zero, Pi.div_apply] using hlim
  · intro n
    rw [hderiv]
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero,
      div_self (ne_of_gt (sq_pos_of_pos (hε n))), sub_self]
