/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! Uniform finite linear combinations through unchanged realization maps. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators NNReal

/-- Coordinatewise qualitative uniform realization convergence is preserved
by every fixed finite scalar combination, along the same sequence and maps. -/
theorem uniform_realization_convergence_finset_combination
    {X : ℕ → Type*} {Z ι : Type*} [Fintype ι]
    (e : ∀ i, X i → Z) (u : ∀ i, ι → X i → ℝ) (F : ι → Z → ℝ)
    (hclose : ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : X i, |u i j x - F j (e i x)| < ε) (c : ι → ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x : X i,
      |(∑ j, c j * u i j x) - ∑ j, c j * F j (e i x)| < ε := by
  intro ε hε
  let B := ∑ j, |c j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hδ : 0 < ε / (B + 1) := div_pos hε (by linarith)
  have hall : ∀ᶠ i in atTop, ∀ j, ∀ x : X i,
      |u i j x - F j (e i x)| < ε / (B + 1) :=
    eventually_all.mpr fun j => hclose j _ hδ
  filter_upwards [hall] with i hi x
  have heq : (∑ j, c j * u i j x) - ∑ j, c j * F j (e i x) =
      ∑ j, c j * (u i j x - F j (e i x)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [heq]
  have hh : |∑ j, c j * (u i j x - F j (e i x))| ≤ B * (ε / (B + 1)) := by
    calc
      _ ≤ ∑ j, |c j * (u i j x - F j (e i x))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |c j| * (ε / (B + 1)) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hi j x).le (abs_nonneg _)
      _ = _ := (Finset.sum_mul ..).symm
  have heq' : (ε / (B + 1)) * (B + 1) = ε := div_mul_cancel₀ _ (by linarith)
  exact hh.trans_lt (by nlinarith)
