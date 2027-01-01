/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fitting bridges to several finite laws at once

First prove a finite alternative by eliminating one variable at a time. A clash between a
lower and an upper bound is itself a nonnegative combination of the original inequalities.
Apply this to weights on pairs of points, with one budget inequality per law.
-/

namespace FiniteBridges
open Finset

variable {I P : Type}

private lemma fitOne [Finite I] (a b : I → ℝ) (hz : ∀ i, a i = 0 → b i ≤ 0)
    (hpn : ∀ i j, 0 < a i → a j < 0 → -a j * b i + a i * b j ≤ 0) :
    ∃ t : ℝ, ∀ i, b i ≤ a i * t := by
  classical
  let := Fintype.ofFinite I
  let f (i : I) := b i / a i
  have cross (i j : I) (hi : 0 < a i) (hj : a j < 0) : f i ≤ f j := by
    apply (div_le_iff₀ hi).mpr
    rw [mul_comm, ← mul_div_assoc]
    apply (le_div_iff_of_neg hj).mpr
    linarith only [hpn i j hi hj]
  suffices ∃ t : ℝ, (∀ i, 0 < a i → f i ≤ t) ∧ (∀ i, a i < 0 → t ≤ f i) by
    obtain ⟨t, hp, hn⟩ := this
    refine ⟨t, fun i ↦ ?_⟩
    rw [mul_comm]
    rcases lt_trichotomy (a i) 0 with h | h | h
    · exact (le_div_iff_of_neg h).mp (hn i h)
    · simpa [h] using hz i h
    · exact (div_le_iff₀ h).mp (hp i h)
  by_cases hp : (univ.filter (fun i ↦ 0 < a i)).Nonempty
  · obtain ⟨i, hi, hm⟩ := exists_max_image _ f hp
    exact ⟨f i, fun j hj ↦ hm j (mem_filter.mpr ⟨mem_univ _, hj⟩),
      fun j hj ↦ cross i j (mem_filter.mp hi).2 hj⟩
  have h0 (i) (hi : 0 < a i) : False := hp ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  by_cases hn : (univ.filter (fun i ↦ a i < 0)).Nonempty
  · obtain ⟨i, _, hm⟩ := exists_min_image _ f hn
    exact ⟨f i, fun j hj ↦ (h0 j hj).elim, fun j hj ↦ hm j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩
  exact ⟨0, fun j hj ↦ (h0 j hj).elim,
    fun j hj ↦ (hn ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩).elim⟩

variable [Fintype I]

private lemma regroup {J : Type} [Fintype J] (d : J → I → ℝ) (z : J → ℝ) (g : I → ℝ) :
    ∑ i, (∑ k, z k * d k i) * g i = ∑ k, z k * ∑ i, d k i * g i := by
  simp only [sum_mul, mul_sum, mul_assoc]
  exact sum_comm

/-- Finite inequalities with unrestricted real unknowns. It suffices to test nonnegative
linear combinations in which all the unknowns cancel. -/
theorem feasible (s : Finset P) (a : I → P → ℝ) (b : I → ℝ)
    (h : ∀ z : I → ℝ, (∀ i, 0 ≤ z i) →
      (∀ p ∈ s, ∑ i, z i * a i p = 0) → ∑ i, z i * b i ≤ 0) :
    ∃ x : P → ℝ, ∀ i, b i ≤ ∑ p ∈ s, a i p * x p := by
  classical
  induction s using Finset.induction_on generalizing I with
  | empty =>
    refine ⟨fun _ ↦ 0, fun i ↦ ?_⟩
    have hi := h (fun j ↦ if j = i then 1 else 0)
      (fun j ↦ by split <;> simp) (by simp)
    simpa [ite_mul] using hi
  | @insert p s hp ih =>
    -- Keep zero rows and combine rows of opposite signs to cancel column p.
    let J := {i // a i p = 0} ⊕ ({i // 0 < a i p} × {i // a i p < 0})
    let d : J → I → ℝ := fun k i ↦ match k with
      | .inl j => if i = j.1 then 1 else 0
      | .inr (j, l) => (if i = j.1 then -a l.1 p else 0) + (if i = l.1 then a j.1 p else 0)
    have hd (k : J) (i : I) : 0 ≤ d k i := by
      rcases k with j | ⟨j, l⟩
      · simp only [d]
        split <;> simp
      · simp only [d]
        exact add_nonneg (by split <;> simp [l.2.le]) (by split <;> simp [j.2.le])
    have hcancel (k : J) : ∑ i, d k i * a i p = 0 := by
      rcases k with j | ⟨j, l⟩
      · simp [d, ite_mul, j.2]
      · simp [d, add_mul, ite_mul, sum_add_distrib]
        ring
    obtain ⟨x, hx⟩ := ih (fun k q ↦ ∑ i, d k i * a i q) (fun k ↦ ∑ i, d k i * b i)
      (by
        intro z hz he
        rw [← regroup]
        apply h _ (fun i ↦ sum_nonneg fun k _ ↦ mul_nonneg (hz k) (hd k i))
        intro q hq
        rw [regroup]
        rcases mem_insert.mp hq with rfl | hq'
        · simp [hcancel]
        · exact he q hq')
    let u (i : I) := b i - ∑ q ∈ s, a i q * x q
    have hu (k : J) : ∑ i, d k i * u i ≤ 0 := by
      simp only [u, mul_sub, sum_sub_distrib, sub_nonpos]
      refine (hx k).trans_eq ?_
      simp only [mul_sum, sum_mul, mul_assoc]
      exact sum_comm
    obtain ⟨t, ht⟩ := fitOne (fun i ↦ a i p) u
      (fun i hi ↦ by simpa [d, ite_mul] using hu (.inl ⟨i, hi⟩))
      (fun i j hi hj ↦ by
        simpa [d, add_mul, ite_mul, sum_add_distrib] using hu (.inr (⟨i, hi⟩, ⟨j, hj⟩)))
    refine ⟨Function.update x p t, fun i ↦ ?_⟩
    rw [sum_insert hp, Function.update_self]
    rw [sum_congr (s₁ := s) rfl (g := fun q ↦ a i q * x q)
      (fun q hq ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hq hp)])]
    exact sub_le_iff_le_add.mp (ht i)

variable [Fintype P]

/-- A homogeneous self-coupling test. The mixing weights need not sum to one.
For symmetric costs it is enough to use symmetric couplings, so we give one marginal. -/
def Test (μ : I → P → ℝ) (D : P → P → ℝ) (C : ℝ) : Prop :=
  ∀ (m : I → ℝ) (γ : P → P → ℝ),
    (∀ i, 0 ≤ m i) → (∀ p q, 0 ≤ γ p q) → (∀ p q, γ p q = γ q p) →
    (∀ p, ∑ q, γ p q = ∑ i, m i * μ i p) →
    ∑ p, ∑ q, γ p q * D p q ≤ 2 * ((∑ i, m i) * C)

private lemma upper {μ : I → P → ℝ} {D : P → P → ℝ} {C : ℝ}
    (x : P → ℝ) (hd : ∀ p q, D p q ≤ x p + x q)
    (hc : ∀ i, ∑ p, μ i p * x p ≤ C) : Test μ D C := by
  intro m γ hm hg hs he
  have one : ∑ p, ∑ q, γ p q * x p ≤ (∑ i, m i) * C := by
    calc
      _ = ∑ p, (∑ i, m i * μ i p) * x p := by simp_rw [← sum_mul, he]
      _ = ∑ i, m i * ∑ p, μ i p * x p := regroup μ m x
      _ ≤ _ := by
        rw [sum_mul]
        exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hc i) (hm i)
  have two : ∑ p, ∑ q, γ p q * x q ≤ (∑ i, m i) * C := by
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦
      congrArg (· * x p) (hs q p))) one
  calc
    _ ≤ ∑ p, ∑ q, γ p q * (x p + x q) :=
      sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hd p q) (hg p q)
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib]
      rw [two_mul]
      exact add_le_add one two

private lemma symmetrize {μ : I → P → ℝ} {D : P → P → ℝ} {C : ℝ}
    (hs : ∀ p q, D p q = D q p) (h : Test μ D C)
    (m : I → ℝ) (z : P → P → ℝ) (hm : ∀ i, 0 ≤ m i) (hz : ∀ p q, 0 ≤ z p q)
    (he : ∀ p, (∑ q, z p q) + (∑ q, z q p) = ∑ i, m i * μ i p) :
    ∑ p, ∑ q, z p q * D p q ≤ (∑ i, m i) * C := by
  have htest := h m (fun p q ↦ z p q + z q p) hm (fun p q ↦ add_nonneg (hz p q) (hz q p))
    (fun p q ↦ add_comm _ _) (by simpa only [sum_add_distrib] using he)
  have swap : ∑ p, ∑ q, z q p * D p q = ∑ p, ∑ q, z p q * D p q := by
    rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ congrArg (z p q * ·) (hs q p)
  simp only [add_mul, sum_add_distrib, swap] at htest
  linarith only [htest]

/-- A single system of bridge weights with all the stated mean budgets exists exactly
when every mixture passes the self-coupling test. In particular this holds for the
absolute difference of two distance matrices. -/
theorem exists_weights_iff (μ : I → P → ℝ) (D : P → P → ℝ) (C : ℝ)
    (hs : ∀ p q, D p q = D q p) :
    (∃ x : P → ℝ, (∀ p q, D p q ≤ x p + x q) ∧ (∀ i, ∑ p, μ i p * x p ≤ C)) ↔
      Test μ D C := by
  classical
  constructor
  · rintro ⟨x, hd, hc⟩
    exact upper x hd hc
  intro h
  let a : (P × P) ⊕ I → P → ℝ := fun k p ↦ match k with
    | .inl (j, l) => (if j = p then 1 else 0) + (if l = p then 1 else 0)
    | .inr i => -μ i p
  let b : (P × P) ⊕ I → ℝ := fun k ↦ match k with
    | .inl (j, l) => D j l
    | .inr _ => -C
  obtain ⟨x, hx⟩ := feasible univ a b (by
    intro w hw he
    let m (i : I) := w (.inr i)
    let z (p q : P) := w (.inl (p, q))
    have bal (p : P) : (∑ q, z p q) + (∑ q, z q p) = ∑ i, m i * μ i p := by
      have hp := he p (mem_univ _)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hp
      apply sub_eq_zero.mp
      simpa [a, mul_add, sum_add_distrib, mul_ite, m, z, sub_eq_add_neg] using hp
    have hu := symmetrize hs h m z (fun i ↦ hw _) (fun p q ↦ hw _) bal
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simpa [b, mul_neg, ← sum_mul, m, z] using sub_nonpos.mpr hu)
  exact ⟨x, fun p q ↦ by simpa [a, b, add_mul, ite_mul, sum_add_distrib] using hx (.inl (p, q)),
    fun i ↦ by simpa [a, b] using hx (.inr i)⟩

end FiniteBridges
