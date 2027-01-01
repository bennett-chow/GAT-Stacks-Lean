import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! The signed prism face cancellation, including degree zero. -/

noncomputable section
namespace IndexTheory.DeRham

private theorem neg_one_pow_mul_self (a : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ a * ((-1 : ℝ) ^ a * x) = x := by
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- The combinatorics of the prism operator. -/
theorem prism_double_sum {n : ℕ} (F : Fin (n + 1) → Fin (n + 2) → ℝ)
    (G : Fin n → Fin (n + 1) → ℝ)
    (hlow : ∀ (j : Fin n) (q : Fin (n + 1)), q ≤ j.castSucc → F j.succ q.castSucc = G j q)
    (hhigh : ∀ (j : Fin n) (q : Fin (n + 1)), j.castSucc < q → F j.castSucc q.succ = G j q)
    (hdiag : ∀ j : Fin n, F j.castSucc j.castSucc.succ = F j.succ j.succ.castSucc) :
    ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * ∑ p : Fin (n + 2), (-1 : ℝ) ^ (p : ℕ) * F i p +
      ∑ p : Fin (n + 1), (-1 : ℝ) ^ (p : ℕ) * ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * G j p =
    F 0 0 - F (Fin.last n) (Fin.last (n + 1)) := by
  set a : Fin (n + 1) → Fin (n + 2) → ℝ :=
    fun i p => (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (p : ℕ) * F i p) with ha
  set b : Fin n → Fin (n + 1) → ℝ :=
    fun j q => (-1 : ℝ) ^ (j : ℕ) * ((-1 : ℝ) ^ (q : ℕ) * G j q) with hb
  -- split each term according to the position of `p` relative to `i`
  have hsplit : ∀ (i : Fin (n + 1)) (p : Fin (n + 2)), a i p =
      ((if (p : ℕ) < i then a i p else 0) + (if (p : ℕ) = i then F i p else 0)) +
        ((if (p : ℕ) = i + 1 then -F i p else 0) + (if (i : ℕ) + 1 < p then a i p else 0)) := by
    intro i p
    rcases lt_trichotomy (p : ℕ) i with h | h | h
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      ring
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega),
        ite_eq_right (by omega), ha]
      dsimp only
      rw [h, neg_one_pow_mul_self]
      ring
    · rcases Nat.lt_or_ge (i + 1 : ℕ) p with h' | h'
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left h']
        ring
      · have hp : (p : ℕ) = i + 1 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hp,
          ite_eq_right (by omega), ha]
        dsimp only
        rw [hp, pow_succ, mul_neg_one, neg_mul, mul_neg, neg_one_pow_mul_self]
        ring
  have hL : ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * ∑ p : Fin (n + 2), (-1 : ℝ) ^ (p : ℕ) * F i p
      = ∑ i, ∑ p, a i p := by
    simp only [ha, Finset.mul_sum]
  have h1 : ∑ i : Fin (n + 1), ∑ p : Fin (n + 2), (if (p : ℕ) < i then a i p else 0) =
      -∑ j : Fin n, ∑ q : Fin (n + 1), (if (q : ℕ) ≤ j then b j q else 0) := by
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun p _ => ite_eq_right (by simp)), zero_add,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    rw [Fin.sum_univ_castSucc, ite_eq_right (by simp only [Fin.val_last, Fin.val_succ]; omega),
      add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : (q : ℕ) ≤ j
    · rw [ite_eq_left (by simp only [Fin.val_castSucc, Fin.val_succ]; omega), ite_eq_left hq,
        ha, hb]
      dsimp only
      rw [hlow j q (Fin.le_def.2 (by rw [Fin.val_castSucc]; exact hq)), Fin.val_succ,
        Fin.val_castSucc, pow_succ]
      ring
    · rw [ite_eq_right (by simp only [Fin.val_castSucc, Fin.val_succ]; omega), ite_eq_right hq,
        neg_zero]
  have h4 : ∑ i : Fin (n + 1), ∑ p : Fin (n + 2), (if (i : ℕ) + 1 < p then a i p else 0) =
      -∑ j : Fin n, ∑ q : Fin (n + 1), (if (j : ℕ) < q then b j q else 0) := by
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun p _ => ite_eq_right (by
      have := p.isLt
      simp only [Fin.val_last]
      omega)), add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_succ, ite_eq_right (by simp), zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : (j : ℕ) < q
    · rw [ite_eq_left (by simp only [Fin.val_castSucc, Fin.val_succ]; omega), ite_eq_left hq,
        ha, hb]
      dsimp only
      rw [hhigh j q (Fin.lt_def.2 (by rw [Fin.val_castSucc]; exact hq)), Fin.val_succ,
        Fin.val_castSucc, pow_succ]
      ring
    · rw [ite_eq_right (by simp only [Fin.val_castSucc, Fin.val_succ]; omega), ite_eq_right hq,
        neg_zero]
  have h2 : ∑ i : Fin (n + 1), ∑ p : Fin (n + 2), (if (p : ℕ) = i then F i p else 0) =
      ∑ i : Fin (n + 1), F i i.castSucc := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_eq_single i.castSucc (fun p hp => ite_eq_right (fun h => hp (Fin.ext
      (by rw [h, Fin.val_castSucc]))))]
    exact ite_eq_left (Fin.val_castSucc i)
  have h3 : ∑ i : Fin (n + 1), ∑ p : Fin (n + 2), (if (p : ℕ) = i + 1 then -F i p else 0) =
      -∑ i : Fin (n + 1), F i i.succ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_eq_single i.succ (fun p hp => ite_eq_right (fun h => hp (Fin.ext
      (by rw [h, Fin.val_succ]))))]
    exact ite_eq_left (Fin.val_succ i)
  have hG : ∑ p : Fin (n + 1), (-1 : ℝ) ^ (p : ℕ) * ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * G j p =
      ∑ j : Fin n, ∑ q : Fin (n + 1), (if (q : ℕ) ≤ j then b j q else 0) +
        ∑ j : Fin n, ∑ q : Fin (n + 1), (if (j : ℕ) < q then b j q else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : (q : ℕ) ≤ j
    · rw [ite_eq_left hq, ite_eq_right (by omega), add_zero, hb]
      ring
    · rw [ite_eq_right hq, ite_eq_left (by omega), zero_add, hb]
      ring
  have e1 : ∑ i : Fin (n + 1), F i i.castSucc =
      F 0 0 + ∑ j : Fin n, F j.succ j.succ.castSucc := by
    rw [Fin.sum_univ_succ, Fin.castSucc_zero]
  have e2 : ∑ i : Fin (n + 1), F i i.succ =
      ∑ j : Fin n, F j.succ j.succ.castSucc + F (Fin.last n) (Fin.last (n + 1)) := by
    rw [Fin.sum_univ_castSucc, Fin.succ_last]
    simp only [hdiag]
  rw [hL, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => hsplit i p]
  simp only [Finset.sum_add_distrib]
  rw [h1, h2, h3, h4, hG, e1, e2]
  ring

end IndexTheory.DeRham
