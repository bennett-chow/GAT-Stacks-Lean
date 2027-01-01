/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ExpandingCutoffs
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # Expanding square cutoffs with energy and second derivative bounds -/

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A single compact exhaustion by smooth square cutoffs controls the
cross-term cost `|dχ|²/χ` and second derivatives at order `(n+1)⁻²`.
The inequality remains meaningful at zeros of the cutoff without division. -/
theorem exists_expanding_square_cutoffs :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∃ χ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n)) ∧
      (∀ n x, χ n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n x, ‖fderiv ℝ (χ n) x‖ ^ 2 ≤ C / ((n : ℝ) + 1) ^ 2 * χ n x) ∧
      (∀ n x, ‖iteratedFDeriv ℝ 2 (χ n) x‖ ≤ D / ((n : ℝ) + 1) ^ 2) ∧
      (∀ K : Set E, IsCompact K → ∀ᶠ n in atTop,
        ∀ x ∈ K, χ n =ᶠ[𝓝 x] (fun _ => 1)) := by
  obtain ⟨A, hA, η, hs, hr, hd, he⟩ := exists_expanding_smooth_cutoffs_all_derivatives (E := E)
  let χ (n : ℕ) (x : E) := η n x ^ 2
  have hfirst (n : ℕ) (x : E) : ‖fderiv ℝ (η n) x‖ ≤ A 1 / ((n : ℝ) + 1) := by
    simpa only [norm_iteratedFDeriv_one, pow_one] using hd 1 n x
  have hsq (n : ℕ) (x : E) : ‖fderiv ℝ (η n) x‖ ^ 2 ≤ A 1 ^ 2 / ((n : ℝ) + 1) ^ 2 := by
    simpa only [div_pow] using pow_le_pow_left₀ (norm_nonneg _) (hfirst n x) 2
  have hA2 := hA 2
  refine ⟨4 * A 1 ^ 2, 2 * A 2 + 2 * A 1 ^ 2, by positivity, by positivity, χ,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(hs n).1.pow 2, (hs n).2.comp_left (g := fun z : ℝ => z ^ 2) (by simp)⟩
  · intro n x
    exact ⟨sq_nonneg _, by dsimp only [χ]; nlinarith [(hr n x).1, (hr n x).2]⟩
  · intro n x
    have hηd := ((hs n).1.differentiable (by simp)) x
    dsimp only [χ]
    rw [fderiv_fun_pow 2 hηd]
    simp only [Nat.reduceSub, pow_one, norm_smul, Real.norm_eq_abs, nsmul_eq_mul]
    have hb := mul_le_mul_of_nonneg_left (hsq n x) (sq_nonneg (2 * η n x))
    calc
      (|2 * η n x| * ‖fderiv ℝ (η n) x‖) ^ 2 =
          (2 * η n x) ^ 2 * ‖fderiv ℝ (η n) x‖ ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ (2 * η n x) ^ 2 * (A 1 ^ 2 / ((n : ℝ) + 1) ^ 2) := hb
      _ = 4 * A 1 ^ 2 / ((n : ℝ) + 1) ^ 2 * η n x ^ 2 := by ring
  · intro n x
    have hb := norm_iteratedFDeriv_mul_le (hs n).1 (hs n).1 x (n := 2) (by simp)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
      Nat.choose_self, Nat.choose_one_right, Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat,
      norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, one_mul, zero_add] at hb
    have hv : ‖η n x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hr n x).1]
      exact (hr n x).2
    have hh := mul_le_mul_of_nonneg_right hv (norm_nonneg (iteratedFDeriv ℝ 2 (η n) x))
    change ‖iteratedFDeriv ℝ 2 (fun z => η n z ^ 2) x‖ ≤ _
    rw [show (fun z => η n z ^ 2) = (fun z => η n z * η n z) by funext z; ring]
    calc
      _ ≤ 2 * ‖iteratedFDeriv ℝ 2 (η n) x‖ + 2 * ‖fderiv ℝ (η n) x‖ ^ 2 := by
        nlinarith only [hb, hh]
      _ ≤ 2 * (A 2 / ((n : ℝ) + 1) ^ 2) + 2 * (A 1 ^ 2 / ((n : ℝ) + 1) ^ 2) := by
        linarith only [hd 2 n x, hsq n x]
      _ = (2 * A 2 + 2 * A 1 ^ 2) / ((n : ℝ) + 1) ^ 2 := by ring
  · intro K hK
    filter_upwards [he K hK] with n hn
    intro x hx
    filter_upwards [hn x hx] with y hy
    simp only [χ, hy, one_pow]
end RicciFlow.Analysis.Calculus
