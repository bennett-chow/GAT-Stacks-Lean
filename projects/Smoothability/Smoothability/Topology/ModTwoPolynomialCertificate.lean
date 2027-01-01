/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoFaceParity
public import Mathlib.Algebra.BigOperators.Ring.List
/-! # Kernel-checked finite mod-two polynomial certificates. -/
public section
namespace Smoothability
variable {α : Type*} [LinearOrder α]
inductive ModTwoPolynomialExpr (α : Type*) where
  | var : α → ModTwoPolynomialExpr α
  | add : ModTwoPolynomialExpr α → ModTwoPolynomialExpr α → ModTwoPolynomialExpr α
  | mul : ModTwoPolynomialExpr α → ModTwoPolynomialExpr α → ModTwoPolynomialExpr α
/-- Insertion used by the exposed certificate normalizer. -/
@[expose] def modTwoMonomialInsert (x : α) : List α → List α
  | [] => [x]
  | y :: l => if x ≤ y then x :: y :: l else y :: modTwoMonomialInsert x l
/-- Exposed insertion sort for small finite monomials. -/
@[expose] def modTwoMonomialSort : List α → List α
  | [] => []
  | x :: l => modTwoMonomialInsert x (modTwoMonomialSort l)
theorem modTwoMonomialInsert_prod (v : α → ZMod 2) (x : α) (l : List α) :
    ((modTwoMonomialInsert x l).map v).prod = v x * (l.map v).prod := by
  induction l with
  | nil => simp [modTwoMonomialInsert]
  | cons y l ih =>
    simp only [modTwoMonomialInsert]
    split_ifs
    · rfl
    · simp only [List.map_cons, List.prod_cons, ih]
      ac_rfl
theorem modTwoMonomialSort_prod (v : α → ZMod 2) (l : List α) :
    ((modTwoMonomialSort l).map v).prod = (l.map v).prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [modTwoMonomialSort, modTwoMonomialInsert_prod, List.map_cons, List.prod_cons, ih]
namespace ModTwoPolynomialExpr
@[expose] def eval (v : α → ZMod 2) : ModTwoPolynomialExpr α → ZMod 2
  | var x => v x
  | add a b => eval v a + eval v b
  | mul a b => eval v a * eval v b
@[expose] def terms : ModTwoPolynomialExpr α → List (List α)
  | var x => [[x]]
  | add a b => terms a ++ terms b
  | mul a b =>
    ((terms a).map fun s => (terms b).map fun t => modTwoMonomialSort (s ++ t)).flatten
theorem eval_eq_sum (v : α → ZMod 2) (e : ModTwoPolynomialExpr α) :
    e.eval v = (e.terms.map fun l => (l.map v).prod).sum := by
  induction e with
  | var x => simp [eval, terms]
  | add a b ha hb => simp only [eval, terms, List.map_append, List.sum_append, ha, hb]
  | mul a b ha hb =>
    simp only [eval, terms, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
    have hp (s t : List α) : ((modTwoMonomialSort (s ++ t)).map v).prod =
        (s.map v).prod * (t.map v).prod := by
      rw [modTwoMonomialSort_prod, List.map_append, List.prod_append]
    simp only [hp, List.sum_map_mul_left, List.sum_map_mul_right, ha, hb]
theorem eval_zero_of_parity (e : ModTwoPolynomialExpr α) (h : faceParity e.terms = ∅)
    (v : α → ZMod 2) : e.eval v = 0 := by
  rw [eval_eq_sum, sum_faceParity, h, Finset.sum_empty]
end ModTwoPolynomialExpr
end Smoothability
