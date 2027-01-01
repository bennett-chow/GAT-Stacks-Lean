/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Algebra.MvPolynomial.Eval

/-! # A uniform exponent for selected monic factors

Mignotte's coefficient bound avoids choosing an ordering of the roots.
The complementary factor is monic, so its Mahler measure is at least one.
The coefficients of either factor are therefore controlled by a binomial
constant times the sum of the absolute values of the original coefficients.
-/

open Function Polynomial

namespace MMPCheck

variable {ι : Type*} [DecidableEq ι]

/-- The degree bound depends on the multivariate polynomial alone. -/
theorem coordinate_line_polynomial (D : MvPolynomial ι ℂ) :
    ∃ N : ℕ, ∀ (x : ι → ℂ) (i : ι), ∃ p : ℂ[X], p.natDegree ≤ N ∧
      ∀ z, p.eval z = MvPolynomial.eval (update x i z) D := by
  induction D using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun _ _ => ⟨C c, ?_, ?_⟩⟩
    · simp
    · intro z
      rw [eval_C, MvPolynomial.eval_C]
  | add D E hD hE =>
    obtain ⟨N, hN⟩ := hD
    obtain ⟨M, hM⟩ := hE
    refine ⟨max N M, ?_⟩
    intro x i
    obtain ⟨p, hp, ep⟩ := hN x i
    obtain ⟨q, hq, eq⟩ := hM x i
    refine ⟨p + q, (natDegree_add_le _ _).trans (max_le_max hp hq), ?_⟩
    intro z
    rw [eval_add, map_add, ep, eq]
  | mul_X D j hD =>
    obtain ⟨N, hN⟩ := hD
    refine ⟨N + 1, ?_⟩
    intro x i
    obtain ⟨p, hp, ep⟩ := hN x i
    have h : ∃ q : ℂ[X], q.natDegree ≤ 1 ∧ ∀ z, q.eval z = update x i z j := by
      by_cases e : j = i
      · subst j
        exact ⟨X, by simp, fun z => by rw [eval_X, update_self]⟩
      exact ⟨C (x j), by simp, fun z => by rw [eval_C, update_of_ne e]⟩
    obtain ⟨q, hq, eq⟩ := h
    refine ⟨p * q, natDegree_mul_le_of_le hp hq, ?_⟩
    intro z
    rw [eval_mul, ep, eq, map_mul, MvPolynomial.eval_X]

private theorem line_estimate (p : ℂ[X]) {N : ℕ} (hp : p.natDegree ≤ N) (z : ℂ) :
    ‖p.eval z‖ ≤ (∑ j ∈ p.support, ‖p.coeff j‖) * (1 + ‖z‖) ^ N := by
  rw [eval_eq_sum, sum_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg z) (le_add_of_nonneg_left zero_le_one) j).trans ?_
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z))
    ((le_natDegree_of_mem_supp j hj).trans hp)

/-- The growth estimate holds for every monic factorization after
specialization, even if no factors have been chosen continuously. -/
theorem monic_factor_growth (q : Polynomial (MvPolynomial ι ℂ)) :
    ∃ N : ℕ, ∀ (x : ι → ℂ) (i : ι) (n : ℕ), ∃ c : ℝ, 0 ≤ c ∧
      ∀ (z : ℂ) (f g : ℂ[X]), g.Monic → f.natDegree ≤ q.natDegree →
        q.map (MvPolynomial.eval (update x i z)) = f * g →
        ‖f.coeff n‖ ≤ c * (1 + ‖z‖) ^ N := by
  choose N hN using fun j => coordinate_line_polynomial (q.coeff j)
  let L := q.support.sup N
  refine ⟨L, ?_⟩
  intro x i n
  choose p hd he using fun j => hN j x i
  let b := fun j => ∑ k ∈ (p j).support, ‖(p j).coeff k‖
  have hb (j : ℕ) : 0 ≤ b j := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hs : 0 ≤ ∑ j ∈ q.support, b j := Finset.sum_nonneg fun j _ => hb j
  refine ⟨q.natDegree.choose n * (∑ j ∈ q.support, b j),
    mul_nonneg (Nat.cast_nonneg _) hs, ?_⟩
  intro z f g hg hf eq
  have hmg : 1 ≤ g.mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by rw [hg.leadingCoeff, norm_one])
  have hm := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure n f g hmg
  rw [← eq] at hm
  refine hm.trans ?_
  rw [mul_assoc]
  refine mul_le_mul ?_ ?_ (mahlerMeasure_nonneg _) (Nat.cast_nonneg _)
  · exact_mod_cast Nat.choose_le_choose n hf
  refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
  rw [sum_def, Finset.sum_mul]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _)
    (fun _ _ _ => norm_nonneg _)).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  rw [coeff_map, ← he j z]
  exact line_estimate (p j) ((hd j).trans (Finset.le_sup hj)) z

end MMPCheck
