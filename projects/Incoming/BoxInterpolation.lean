/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Lagrange

/-! # From bounded separate degrees to polynomial coefficients

A coefficient of a locally selected polynomial factor is known to be
polynomial on each coordinate line in a box. A common degree bound gives
a single polynomial in the parameters. No multivariable extension theorem
is needed.
-/

open Set Function

namespace MMPCheck

variable {k ι : Type*} [Field k]

private theorem eval_in_one_coordinate (x : ι → k) (i : ι) (p : Polynomial k) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X i) p) = p.eval (x i) := by
  have h := AlgHom.congr_fun
    (Polynomial.aeval_algHom (MvPolynomial.aeval x : MvPolynomial ι k →ₐ[k] k)
      (MvPolynomial.X i)) p
  rw [MvPolynomial.aeval_X] at h
  exact h.symm

/-- Interpolate on one new coordinate at each induction step. The other
parameters are allowed to vary independently across their entire sets. -/
theorem interpolate_on_box [Finite ι] [DecidableEq ι] (U : ι → Set k)
    (hu : ∀ i, (U i).Infinite) (f : (ι → k) → k) (N : ℕ)
    (h : ∀ x, (∀ i, x i ∈ U i) → ∀ i, ∃ p : Polynomial k,
      p.natDegree ≤ N ∧ ∀ z ∈ U i, p.eval z = f (update x i z)) :
    ∃ q : MvPolynomial ι k, ∀ x, (∀ i, x i ∈ U i) → MvPolynomial.eval x q = f x := by
  classical
  let Box (x : ι → k) := ∀ i, x i ∈ U i
  have update_mem (x : ι → k) (hx : Box x) (i : ι) (z : k) (hz : z ∈ U i) :
      Box (update x i z) := by
    intro j
    by_cases e : j = i
    · subst j
      rw [update_self]
      exact hz
    rw [update_of_ne e]
    exact hx j
  have step (S : Finset ι) :
      ∀ a, Box a → ∃ q : MvPolynomial ι k,
        ∀ x u, Box u → (∀ j ∈ S, u j = x j) → (∀ j ∉ S, u j = a j) →
          MvPolynomial.eval x q = f u := by
    induction S using Finset.induction_on with
    | empty =>
      intro a _
      refine ⟨MvPolynomial.C (f a), ?_⟩
      intro x u _ _ hx
      rw [show u = a from funext fun j => hx j (Finset.notMem_empty _), MvPolynomial.eval_C]
    | @insert i S hi ih =>
      intro a ha
      obtain ⟨T, hT, hc⟩ := (hu i).exists_subset_card_eq (N + 1)
      have aux (z : k) : ∃ q : MvPolynomial ι k, z ∈ T →
          ∀ x u, Box u → (∀ j ∈ S, u j = x j) → (∀ j ∉ S, u j = update a i z j) →
            MvPolynomial.eval x q = f u := by
        by_cases hz : z ∈ T
        · obtain ⟨q, hq⟩ := ih _ (update_mem a ha i z (hT hz))
          exact ⟨q, fun _ => hq⟩
        exact ⟨0, fun e => (hz e).elim⟩
      choose q hq using aux
      refine ⟨∑ z ∈ T, q z * Polynomial.aeval (MvPolynomial.X i) (Lagrange.basis T id z), ?_⟩
      intro x u hu es heq
      obtain ⟨p, hp, eval⟩ := h u hu i
      have hd : p.degree < T.card :=
        Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
          (by rw [hc]; exact Nat.lt_succ_of_le hp))
      have he := Lagrange.eq_interpolate (Set.injOn_id (T : Set k)) hd
      rw [← show p.eval (x i) = f u from by
        rw [← es i (Finset.mem_insert_self i S), eval _ (hu i), update_eq_self]]
      refine Eq.trans ?_ (congrArg (Polynomial.eval (x i)) he.symm)
      rw [map_sum, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl
      intro z hz
      have hcoords : ∀ j ∉ S, update u i z j = update a i z j := by
        intro j hj
        by_cases hji : j = i
        · subst j
          simp only [update_self]
        rw [update_of_ne hji, update_of_ne hji]
        exact heq j (by simp [hji, hj])
      rw [map_mul, eval_in_one_coordinate, Polynomial.eval_mul, Polynomial.eval_C]
      change MvPolynomial.eval x (q z) * _ = p.eval z * _
      rw [eval z (hT hz)]
      have hconst : MvPolynomial.eval x (q z) = f (update u i z) := by
        refine hq z hz x _ (update_mem u hu i z (hT hz)) ?_ hcoords
        intro j hj
        rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
        exact es j (Finset.mem_insert_of_mem hj)
      rw [hconst]
  let := Fintype.ofFinite ι
  choose a ha using fun i => (hu i).nonempty
  obtain ⟨q, hq⟩ := step Finset.univ a ha
  exact ⟨q, fun x hx => hq x x hx (fun _ _ => rfl) (by simp)⟩

end MMPCheck
