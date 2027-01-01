/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # Entrywise bounds for nonnegative symmetric bilinear forms

Finite families may be empty or linearly dependent.
-/
set_option autoImplicit false
open scoped BigOperators
namespace LinearMap.BilinForm
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- Positivity at the sum and difference controls a mixed entry. -/
theorem two_mul_abs_le_self_add (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsSymm) (hpos : ∀ v, 0 ≤ B v v) (u v : V) :
    2 * |B u v| ≤ B u u + B v v := by
  have hp := hpos (u + v)
  have hm := hpos (u - v)
  simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, hB.eq v u] at hp hm
  rcases le_total 0 (B u v) with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

/-- Entrywise absolute sum is bounded by cardinality times diagonal sum. -/
theorem sum_abs_le_card_mul_diag {ι : Type*} [Fintype ι]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (hpos : ∀ v, 0 ≤ B v v)
    (e : ι → V) :
    (∑ i, ∑ j, |B (e i) (e j)|) ≤ (Fintype.card ι : ℝ) * ∑ i, B (e i) (e i) := by
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      two_mul_abs_le_self_add B hB hpos (e i) (e j)))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hb
  linarith
end LinearMap.BilinForm
namespace LinearMap.BilinForm
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- Two forms with a common nonnegative-order lower bound have controlled entrywise difference. -/
theorem sum_abs_sub_le_of_common_lower {ι : Type*} [Fintype ι]
    (B D C : LinearMap.BilinForm ℝ V)
    (hB : (B - C).IsSymm) (hD : (D - C).IsSymm)
    (hBC : ∀ v, C v v ≤ B v v) (hDC : ∀ v, C v v ≤ D v v) (e : ι → V) :
    (∑ i, ∑ j, |B (e i) (e j) - D (e i) (e j)|) ≤
      (Fintype.card ι : ℝ) * ∑ i, (B (e i) (e i) + D (e i) (e i) - 2*C (e i) (e i)) := by
  have hb := sum_abs_le_card_mul_diag (B - C) hB (fun v => sub_nonneg.mpr (hBC v)) e
  have hd := sum_abs_le_card_mul_diag (D - C) hD (fun v => sub_nonneg.mpr (hDC v)) e
  have hm := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      abs_sub_le (B (e i) (e j)) (C (e i) (e j)) (D (e i) (e j))))
  simp only [LinearMap.sub_apply] at hb hd
  simp_rw [abs_sub_comm (C _ _) (D _ _)] at hm
  simp only [Finset.sum_add_distrib] at hm
  calc
    _ ≤ _ := hm
    _ ≤ _ := add_le_add hb hd
    _ = _ := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
end LinearMap.BilinForm
