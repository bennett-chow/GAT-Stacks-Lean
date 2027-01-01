/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial moments from a lower bound and an exponential moment -/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace Real

/-- A lower bound controls the negative tail; one exponential controls
every absolute natural power on the positive tail. -/
theorem abs_pow_le_lower_bound_add_exp {x B : ℝ} (hB : 0 ≤ B) (hxB : -B ≤ x) (m : ℕ) :
    |x| ^ m ≤ B ^ m + (2 : ℝ) ^ m * (m.factorial : ℝ) * exp (x / 2) := by
  by_cases hx : 0 ≤ x
  · have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hp := (div_le_iff₀ hfac).mp
      (pow_div_factorial_le_exp (x / 2) (div_nonneg hx (by norm_num)) m)
    have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ (2 : ℝ) ^ m by positivity)
    have he : (2 : ℝ) ^ m * (x / 2) ^ m = x ^ m := by
      rw [← mul_pow]
      congr 1
      ring
    rw [he] at hh
    rw [abs_of_nonneg hx]
    nlinarith only [hh, pow_nonneg hB m]
  · have habs : |x| ≤ B := by rw [abs_of_nonpos (not_le.mp hx).le]; linarith only [hxB]
    exact (pow_le_pow_left₀ (abs_nonneg x) habs m).trans
      (le_add_of_nonneg_right (by positivity))

end Real

namespace MeasureTheory

/-- A finite exponential moment and a lower bound give integrability and
an explicit bound for every absolute polynomial moment on a probability space. -/
theorem integrable_abs_pow_and_integral_le_of_lower_exp
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ x, -B ≤ f x)
    (hf : AEStronglyMeasurable f μ)
    (he : Integrable (fun x => Real.exp (f x / 2)) μ) (m : ℕ) :
    Integrable (fun x => |f x| ^ m) μ ∧
      (∫ x, |f x| ^ m ∂μ) ≤ B ^ m + (2 : ℝ) ^ m * (m.factorial : ℝ) *
        ∫ x, Real.exp (f x / 2) ∂μ := by
  let C := (2 : ℝ) ^ m * (m.factorial : ℝ)
  have hi : Integrable (fun x => B ^ m + C * Real.exp (f x / 2)) μ :=
    (integrable_const _).add (he.const_mul C)
  have hp (x : X) : |f x| ^ m ≤ B ^ m + C * Real.exp (f x / 2) :=
    Real.abs_pow_le_lower_bound_add_exp hB (hfB x) m
  have hfi : Integrable (fun x => |f x| ^ m) μ := hi.mono'
    ((continuous_abs.comp_aestronglyMeasurable hf).pow m)
    (Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg (f x)) m)] using hp x))
  refine ⟨hfi, (integral_mono hfi hi hp).trans_eq ?_⟩
  rw [integral_add (integrable_const _) (he.const_mul C), integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rfl

end MeasureTheory
