/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.NormedRing.OrderedProductLimit
import Mathlib.Analysis.Normed.Module.Basic

/-! # Convergence of ordered products and their Leibniz recurrences

The ring norm can be a uniform norm while the module norm is an Lp norm.
This proves the convergence estimate before identifying the module limit as
an actual weak derivative. That identification requires closedness of the
particular derivative operator and is not assumed or claimed here.
-/

open Filter MulOpposite
open scoped Topology
namespace Units
variable {R V : Type*} [NormedRing R] [CompleteSpace R]
  [NormedAddCommGroup V] [CompleteSpace V]
  [Module R V] [Module Rᵐᵒᵖ V] [IsBoundedSMul R V] [IsBoundedSMul Rᵐᵒᵖ V]

/-- Summable changes of an ordered product and summable Leibniz forcing
produce limits of the product, its inverse, the Leibniz sequence, and the
inverse Leibniz expression, with an explicit bound and tail estimate.
No prior bound on the Leibniz sequence is required. -/
theorem exists_limit_of_summable_left_changes_leibniz
    (u F : ℕ → Rˣ) (du dF : ℕ → V)
    (hF : ∀ n, F (n + 1) = u n * F n)
    (hdF : ∀ n, dF (n + 1) = (u n : R) • dF n + op (F n : R) • du n)
    (hsmall : ∀ n, ‖(u n : R) - 1‖ ≤ 1 / 2)
    (hsum : Summable fun n => ‖(u n : R) - 1‖)
    (hdsum : Summable fun n => ‖du n‖) :
    let B := Real.exp (∑' n, ‖(u n : R) - 1‖) * ‖(F 0 : R)‖
    let C := Real.exp (∑' n, ‖(u n : R) - 1‖) * (‖dF 0‖ + B * ∑' n, ‖du n‖)
    ∃ z : Rˣ, ∃ dz : V,
      Tendsto (fun n => (F n : R)) atTop (𝓝 (z : R)) ∧
      Tendsto (fun n => (↑(F n)⁻¹ : R)) atTop (𝓝 (↑z⁻¹ : R)) ∧
      Tendsto dF atTop (𝓝 dz) ∧
      Tendsto (fun n => -(op (↑(F n)⁻¹ : R) • ((↑(F n)⁻¹ : R) • dF n)))
        atTop (𝓝 (-(op (↑z⁻¹ : R) • ((↑z⁻¹ : R) • dz)))) ∧
      ‖dz‖ ≤ C ∧
      ∀ n, ‖dF n - dz‖ ≤ C * ∑' k, ‖(u (n + k) : R) - 1‖ +
        B * ∑' k, ‖du (n + k)‖ := by
  dsimp only
  let B := Real.exp (∑' n, ‖(u n : R) - 1‖) * ‖(F 0 : R)‖
  have hB : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hinc (n : ℕ) : ‖(F (n + 1) : R) - F n‖ ≤
      ‖(u n : R) - 1‖ * ‖(F n : R)‖ := by
    rw [hF, Units.val_mul]
    have he : (u n : R) * F n - F n = ((u n : R) - 1) * F n := by
      rw [sub_mul, one_mul]
    rw [he]
    exact norm_mul_le _ _
  have hbound (n : ℕ) : ‖(F n : R)‖ ≤ B := by
    refine (norm_le_exp_sum_of_relative_increments (x := fun i => (F i : R))
      (fun i => norm_nonneg ((u i : R) - 1)) hinc n).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (hsum.sum_le_tsum (Finset.range n)
        (fun i _ => norm_nonneg _))) (norm_nonneg _)
  have hdincr (n : ℕ) : ‖dF (n + 1) - dF n‖ ≤
      ‖(u n : R) - 1‖ * ‖dF n‖ + B * ‖du n‖ := by
    have he : dF (n + 1) - dF n =
        ((u n : R) - 1) • dF n + op (F n : R) • du n := by
      rw [hdF, sub_smul, one_smul]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _)
      ((norm_smul_le _ _).trans (by
        simpa only [norm_op] using mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg (du n)))))
  obtain ⟨z, hz, hzi, _, _, _⟩ :=
    exists_unit_limit_of_summable_left_changes u F hF hsmall hsum
  obtain ⟨dz, hdz, hdzb, hdzt⟩ := exists_limit_of_summable_relative_increments_add
    (fun n => norm_nonneg ((u n : R) - 1))
    (fun n => mul_nonneg hB (norm_nonneg (du n))) hsum (hdsum.mul_left B) hdincr
  refine ⟨z, dz, hz, hzi, hdz, ?_, ?_, ?_⟩
  · exact ((continuous_op.tendsto _ |>.comp hzi).smul (hzi.smul hdz)).neg
  · simpa only [tsum_mul_left] using hdzb
  · intro n
    simpa only [tsum_mul_left] using hdzt n

end Units
