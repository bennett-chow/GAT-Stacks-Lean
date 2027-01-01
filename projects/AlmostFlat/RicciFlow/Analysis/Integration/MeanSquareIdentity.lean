/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average

/-! # Exact mean-square identities for finite measures

These identities include the zero measure. The double-integral identity
retains the factor two needed when converting pairwise estimates into a
Poincare inequality.
-/

noncomputable section
open MeasureTheory
namespace MeasureTheory
variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The mean is the exact orthogonal projection onto constants in L2. -/
theorem integral_norm_sub_const_sq_eq
    {f : X → F} (hf : MemLp f 2 μ) (c : F) :
    (∫ x, ‖f x - c‖ ^ 2 ∂μ) =
      (∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ) +
        μ.real Set.univ * ‖(⨍ y, f y ∂μ) - c‖ ^ 2 := by
  let m := ⨍ y, f y ∂μ
  have hres : Integrable (fun x => f x - m) μ :=
    (hf.integrable (by norm_num)).sub (integrable_const m)
  have hsq : Integrable (fun x => ‖f x - m‖ ^ 2) μ :=
    (hf.sub (memLp_const m)).norm.integrable_sq
  have hcross : Integrable (fun x => inner ℝ (f x - m) (m - c)) μ :=
    hres.inner_const (m - c)
  have hzero : (∫ x, inner ℝ (f x - m) (m - c) ∂μ) = 0 := by
    have hh := integral_inner (𝕜 := ℝ) hres (m - c)
    simp only [real_inner_comm] at hh
    rw [hh, integral_sub_average μ f, inner_zero_right]
  have hpoint (x : X) : ‖f x - c‖ ^ 2 =
      ‖f x - m‖ ^ 2 + 2 * inner ℝ (f x - m) (m - c) + ‖m - c‖ ^ 2 := by
    rw [show f x - c = (f x - m) + (m - c) by abel, norm_add_sq_real]
  have hsum : Integrable (fun x => ‖f x - m‖ ^ 2 +
      2 * inner ℝ (f x - m) (m - c)) μ := hsq.add (hcross.const_mul 2)
  simp_rw [hpoint]
  rw [integral_add hsum (integrable_const _),
    integral_add hsq (hcross.const_mul 2), integral_const_mul, hzero,
    mul_zero, add_zero, integral_const, smul_eq_mul]

/-- Pairwise mean-square distance equals twice the mass times variance. -/
theorem integral_integral_norm_sub_sq_eq
    {f : X → F} (hf : MemLp f 2 μ) :
    (∫ x, ∫ y, ‖f x - f y‖ ^ 2 ∂μ ∂μ) =
      2 * μ.real Set.univ * ∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ := by
  let m := ⨍ y, f y ∂μ
  have hsq : Integrable (fun x => ‖f x - m‖ ^ 2) μ :=
    (hf.sub (memLp_const m)).norm.integrable_sq
  have hpoint (x : X) : (∫ y, ‖f x - f y‖ ^ 2 ∂μ) =
      (∫ y, ‖f y - m‖ ^ 2 ∂μ) + μ.real Set.univ * ‖f x - m‖ ^ 2 := by
    simp_rw [norm_sub_rev (f x)]
    rw [integral_norm_sub_const_sq_eq hf (f x), norm_sub_rev m]
  simp_rw [hpoint]
  rw [integral_add (integrable_const _) (hsq.const_mul _), integral_const,
    integral_const_mul, smul_eq_mul]
  ring

end MeasureTheory
