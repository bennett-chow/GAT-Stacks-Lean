/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
/-! # Finite parity certificates for face formulas. -/
public section

open scoped BigOperators
namespace Smoothability
variable {α : Type*} [DecidableEq α]
@[expose] def faceParity : List α → Finset α
  | [] => ∅
  | a :: l => if a ∈ faceParity l then (faceParity l).erase a
    else insert a (faceParity l)
theorem sum_faceParity (l : List α) (v : α → ZMod 2) :
    (l.map v).sum = ∑ a ∈ faceParity l, v a := by
  induction l with
  | nil => simp [faceParity]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, faceParity]
    split_ifs with ha
    · rw [ih, ← Finset.sum_erase_add _ _ ha]
      rw [add_comm (∑ x ∈ (faceParity l).erase a, v x), ← add_assoc, CharTwo.add_self_eq_zero,
        zero_add]
    · rw [Finset.sum_insert (by simpa only [faceParity] using ha), ih]
theorem eval_eq_of_faceParity {l m : List α} (h : faceParity (l ++ m) = ∅)
    (v : α → ZMod 2) : (l.map v).sum = (m.map v).sum := by
  have he := sum_faceParity (l ++ m) v
  rw [h, Finset.sum_empty, List.map_append, List.sum_append] at he
  exact (eq_neg_of_add_eq_zero_left he).trans (CharTwo.neg_eq _)
end Smoothability
