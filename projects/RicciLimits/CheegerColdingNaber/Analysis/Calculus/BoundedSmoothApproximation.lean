/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-! Bounded smooth monotone contractions approximating the identity. -/
noncomputable section
open Set Filter
open scoped Topology NNReal ContDiff

/-- There are bounded smooth monotone normal contractions converging to the
identity, with derivatives converging to one at every real point. -/
theorem Real.exists_bounded_smooth_contractions :
    ∃ ψ : ℕ → ℝ → ℝ, (∀ n, LipschitzWith 1 (ψ n)) ∧
      (∀ n, ψ n 0 = 0) ∧ (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
      (∀ n, Monotone (ψ n)) ∧ (∀ n, ∃ C : ℝ≥0, ∀ t, |ψ n t| ≤ C) ∧
      (∀ t, Tendsto (fun n => ψ n t) atTop (𝓝 t)) ∧
      (∀ t, Tendsto (fun n => deriv (ψ n) t) atTop (𝓝 1)) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ψ (n : ℕ) (t : ℝ) := Real.arctan (ε n * t) / ε n
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (ψ n) (1 / (1 + (ε n * t) ^ 2)) t := by
    have h := (((hasDerivAt_id t).const_mul (ε n)).arctan).div_const (ε n)
    change HasDerivAt (ψ n) ((1 / (1 + (ε n * t) ^ 2) * (ε n * 1)) / ε n) t at h
    convert h using 1
    field_simp [ne_of_gt (hε n)]
  have hderiv (n : ℕ) (t : ℝ) : deriv (ψ n) t = 1 / (1 + (ε n * t) ^ 2) :=
    (hd n t).deriv
  have hb (n : ℕ) (t : ℝ) : deriv (ψ n) t ∈ Icc (0 : ℝ) 1 := by
    rw [hderiv]
    have hp : 0 < 1 + (ε n * t) ^ 2 := by positivity
    exact ⟨div_nonneg zero_le_one hp.le, (div_le_one hp).mpr (by nlinarith [sq_nonneg (ε n * t)])⟩
  have hLip (n : ℕ) : LipschitzWith 1 (ψ n) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hd n t).differentiableAt)
    intro t
    change ‖deriv (ψ n) t‖ ≤ (1 : ℝ)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hb n t).1] using (hb n t).2
  refine ⟨ψ, hLip, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simp only [ψ, mul_zero, Real.arctan_zero, zero_div]
  · intro n
    exact (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const (ε n)
  · intro n
    exact monotone_of_deriv_nonneg (fun t => (hd n t).differentiableAt) (fun t => (hb n t).1)
  · intro n
    refine ⟨⟨Real.pi / 2 / ε n, by positivity⟩, fun t => ?_⟩
    change |Real.arctan (ε n * t) / ε n| ≤ Real.pi / 2 / ε n
    rw [abs_div, abs_of_pos (hε n)]
    apply div_le_div_of_nonneg_right _ (hε n).le
    exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,
      (Real.arctan_lt_pi_div_two _).le⟩
  · intro t
    have hd0 : HasDerivAt (fun s : ℝ => Real.arctan (s * t)) t 0 := by
      simpa only [id_eq, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero, div_one,
        one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const t).arctan
    have hep : Tendsto ε atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hεlim, Eventually.of_forall hε⟩
    simpa only [ψ, Function.comp_def, zero_add, mul_zero, zero_mul,
      Real.arctan_zero, sub_zero, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hd0.tendsto_slope_zero_right.comp hep
  · intro t
    have hden : Tendsto (fun n => 1 + (ε n * t) ^ 2) atTop (𝓝 (1 : ℝ)) := by
      simpa only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add ((hεlim.mul_const t).pow 2)
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
    change Tendsto (fun n => 1 / (1 + (ε n * t) ^ 2)) atTop (𝓝 (1 / 1 : ℝ)) at hlim
    simpa only [hderiv, div_one] using hlim
