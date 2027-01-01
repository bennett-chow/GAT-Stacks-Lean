/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.FiniteAverages
import RicciFlow.Analysis.Elliptic.DiskCombination

/-! # From strict approximations to a circle mean inequality

Only one rotated restriction is approximated at a time. The functions
on the disk need not be rotations of a single smooth function. Finite
weights independent of the boundary point allow one maximum argument.
-/

open Set MeasureTheory
open scoped ContDiff

namespace Complex

variable {f : ℂ → ℝ}

/-- Uniformly approximate all translates of the boundary average using
one finite convex combination. -/
theorem exists_finite_rotations (μ : Measure Circle) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] (hf : Continuous (fun y : Circle => f y))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset Circle) (w : Circle → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1 ∧
      ∀ y : Circle, ∑ i ∈ s, w i * f ((i : ℂ) * y) ≤ (∫ i : Circle, f i ∂μ) + ε := by
  have h : Continuous (Function.uncurry (fun i y : Circle => f (↑(i * y) : ℂ))) :=
    hf.comp (continuous_fst.mul continuous_snd)
  obtain ⟨s, w, hw, total, high⟩ := exists_finite_upper_average μ h he
  refine ⟨s, w, hw, total, fun y => ?_⟩
  have e := integral_mul_right_eq_self (μ := μ) (fun i : Circle => f i) y
  exact (high y).trans_eq (congrArg (· + ε) e)

/-- Each rotation can have its own smooth strict approximation. -/
def HasStrictDiskApproximation (f : ℂ → ℝ) : Prop :=
  ∀ i : Circle, ∀ ε : ℝ, 0 < ε → ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧
    (∀ z : ℂ, ‖z‖ < 1 → 0 < diskLevi g z) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → |g z - f ((i : ℂ) * z)| ≤ ε

/-- A finite average has a boundary maximum. The center contributes
one approximation error and the boundary contributes two. -/
theorem HasStrictDiskApproximation.submean (approx : HasStrictDiskApproximation f)
    (hf : Continuous (fun y : Circle => f y)) (μ : Measure Circle) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] : f 0 ≤ ∫ i : Circle, f i ∂μ := by
  by_contra! gap
  let ε := (f 0 - ∫ i : Circle, f i ∂μ) / 4
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨s, w, hw, total, high⟩ := exists_finite_rotations μ hf he
  choose g hg strict near using fun i => approx i ε he
  have c : Continuous (fun z => ∑ i ∈ s, w i * g i z) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hg i).continuous
  obtain ⟨y, hy⟩ := exists_circle_ge_center c (fun z hz =>
    diskLevi_combination_pos hg hw total (fun i => strict i z hz))
  have lower : f 0 - ε ≤ ∑ i ∈ s, w i * g i 0 := by
    calc
      _ = ∑ i ∈ s, w i * (f 0 - ε) := by rw [← Finset.sum_mul, total, one_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
        have lo := (abs_le.mp (near i 0 (by simp))).1
        rw [mul_zero] at lo
        linarith
  have upper : ∑ i ∈ s, w i * g i y ≤ (∫ i : Circle, f i ∂μ) + ε + ε := by
    calc
      _ ≤ ∑ i ∈ s, w i * (f ((i : ℂ) * y) + ε) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
        linarith [(abs_le.mp (near i y (Circle.norm_coe y).le)).2]
      _ ≤ _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul]
        exact add_le_add_left (high y) _
  have bound := (lower.trans hy).trans upper
  unfold ε at bound
  linarith

end Complex
