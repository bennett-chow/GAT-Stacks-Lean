/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! An explicit ambient bound for finite scalar combinations. -/
noncomputable section
open scoped BigOperators NNReal

/-- Finite scalar combinations of unit-Lipschitz real functions have the
actual l1 coefficient bound. This supplies an ambient extension bound before
the sharper intrinsic limit argument is applied. -/
theorem LipschitzWith.finset_scalar_combination
    {Z ι : Type*} [PseudoMetricSpace Z] [Fintype ι]
    {F : ι → Z → ℝ} (hF : ∀ j, LipschitzWith 1 (F j)) (c : ι → ℝ) :
    LipschitzWith (∑ j, ‖c j‖₊) (fun x => ∑ j, c j * F j x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  have heq : (fun j => c j * F j x - c j * F j y) =
      fun j => c j * (F j x - F j y) := by funext j; ring
  rw [heq]
  calc
    _ ≤ ∑ j, |c j * (F j x - F j y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |c j| * dist x y := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      have hh := (hF j).dist_le_mul x y
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hh
      exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    _ = _ := by simp only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs, Finset.sum_mul]
