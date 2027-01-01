/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.MehlerDerivative

/-! # Second-order regularity of the actual Mehler average -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bounded C1 inputs with bounded differential have C1 Mehler averages. -/
theorem contDiff_one_mehler {h : E → F} (hh : ContDiff ℝ 1 h)
    {B D : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D) (t : ℝ) :
    ContDiff ℝ 1 (mehler h t) := by
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun x => (hasFDerivAt_mehler hh hB hD t x).differentiableAt, ?_⟩
  have he : fderiv ℝ (mehler h t) = fun x => Real.exp (-t) • mehler (fderiv ℝ h) t x :=
    funext fun x => fderiv_mehler hh hB hD t x
  rw [he]
  exact (continuous_mehler (hh.continuous_fderiv (by simp)) hD t).const_smul (Real.exp (-t))

/-- The actual second Frechet differential commutes with Mehler averaging,
with the exact exp(-2t) factor. -/
theorem fderiv_fderiv_mehler {h : E → F} (hh : ContDiff ℝ 2 h)
    {B D H : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) (t : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (mehler h t)) x =
      Real.exp (-2 * t) • mehler (fderiv ℝ (fderiv ℝ h)) t x := by
  have h1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have he : fderiv ℝ (mehler h t) = Real.exp (-t) • mehler (fderiv ℝ h) t :=
    funext fun y => fderiv_mehler h1 hB hD t y
  rw [he, fderiv_const_smul (hasFDerivAt_mehler hd1 hD hH t x).differentiableAt,
    fderiv_mehler hd1 hD hH, smul_smul, ← Real.exp_add]
  congr 2
  ring

/-- Bounded C2 inputs with bounded first and second differentials have C2 averages. -/
theorem contDiff_two_mehler {h : E → F} (hh : ContDiff ℝ 2 h)
    {B D H : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) (t : ℝ) :
    ContDiff ℝ 2 (mehler h t) := by
  have h1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have he : fderiv ℝ (mehler h t) = Real.exp (-t) • mehler (fderiv ℝ h) t :=
    funext fun y => fderiv_mehler h1 hB hD t y
  change ContDiff ℝ (1 + 1) (mehler h t)
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨(contDiff_one_mehler h1 hB hD t).differentiable (by simp), by simp, ?_⟩
  rw [he]
  exact (contDiff_one_mehler hd1 hD hH t).const_smul (Real.exp (-t))


/-- Exact differential norm bound for the actual average. -/
theorem norm_fderiv_mehler_le {h : E → F} (hh : ContDiff ℝ 1 h)
    {B D : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (t : ℝ) (x : E) : ‖fderiv ℝ (mehler h t) x‖ ≤ Real.exp (-t) * D := by
  rw [fderiv_mehler hh hB hD, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (norm_mehler_le hD t x) (Real.exp_pos _).le

/-- Exact second-differential norm bound for the actual average. -/
theorem norm_fderiv_fderiv_mehler_le {h : E → F} (hh : ContDiff ℝ 2 h)
    {B D H : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) (t : ℝ) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (mehler h t)) x‖ ≤ Real.exp (-2 * t) * H := by
  rw [fderiv_fderiv_mehler hh hB hD hH, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (norm_mehler_le hH t x) (Real.exp_pos _).le

end RicciFlow.Analysis.Gaussian

