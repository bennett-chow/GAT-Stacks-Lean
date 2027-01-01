/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import BoxInterpolation
import PuncturedGrowth
import Mathlib.Algebra.Polynomial.Degree.Units

/-! # Recovering a polynomial factor from its coefficient functions

A putative separation of the simple roots selects two monic factors.
For each coefficient we use only one-variable differentiability and a
polynomial bound on the punctured coordinate lines through a box. The
exceptional sets and multiplicative constants may depend on the line.
-/

open Set Function Polynomial

namespace MMPCheck

variable {ι : Type*} [Finite ι] [DecidableEq ι]

/-- The number N bounds the growth exponent for all the parallel lines
and all coordinate directions. It may depend on the coefficient. -/
def LineGrowth (U : ι → Set ℂ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ N : ℕ, ∀ x, (∀ i, x i ∈ U i) → ∀ i, ∃ S : Set ℂ, S.Finite ∧ U i ⊆ Sᶜ ∧
    DifferentiableOn ℂ (fun z => f (update x i z)) Sᶜ ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∉ S, ‖f (update x i z)‖ ≤ c * (1 + ‖z‖) ^ N

/-- Interpolate one coefficient at a time. The known degree bound in the
root variable suffices to control the number of coefficients needed. -/
theorem recover_factor (U : ι → Set ℂ) (hu : ∀ i, (U i).Infinite)
    (f : (ι → ℂ) → ℂ[X]) (r : ℕ)
    (hd : ∀ x, (∀ i, x i ∈ U i) → (f x).natDegree ≤ r)
    (hg : ∀ n, LineGrowth U (fun x => (f x).coeff n)) :
    ∃ F : Polynomial (MvPolynomial ι ℂ), ∀ x, (∀ i, x i ∈ U i) →
      F.map (MvPolynomial.eval x) = f x := by
  have aux (n : ℕ) : ∃ p : MvPolynomial ι ℂ, ∀ x, (∀ i, x i ∈ U i) →
      MvPolynomial.eval x p = (f x).coeff n := by
    obtain ⟨N, hN⟩ := hg n
    apply interpolate_on_box U hu (fun x => (f x).coeff n) N
    intro x hx i
    obtain ⟨S, hs, sub, diff, c, hc, bound⟩ := hN x hx i
    obtain ⟨p, hp, e⟩ := polynomial_of_finite_punctures S hs _ diff c hc N bound
    exact ⟨p, hp, fun z hz => e z (sub hz)⟩
  choose P hP using aux
  refine ⟨∑ n ∈ Finset.range (r + 1), monomial n (P n), ?_⟩
  intro x hx
  rw [Polynomial.map_sum]
  refine Eq.trans ?_ ((f x).as_sum_range' _ (Nat.lt_succ_of_le (hd x hx))).symm
  apply Finset.sum_congr rfl
  intro n _
  rw [Polynomial.map_monomial, hP n x hx]

/-- The two specialized factors only need to have positive degree at
one parameter. Factorization on the entire box forces a global identity. -/
theorem no_line_factorization (q : Polynomial (MvPolynomial ι ℂ)) (hq : Irreducible q)
    (U : ι → Set ℂ) (hu : ∀ i, (U i).Infinite)
    (f g : (ι → ℂ) → ℂ[X]) (r : ℕ)
    (hd : ∀ x, (∀ i, x i ∈ U i) → (f x).natDegree ≤ r ∧ (g x).natDegree ≤ r)
    (hg : ∀ n, LineGrowth U (fun x => (f x).coeff n) ∧ LineGrowth U (fun x => (g x).coeff n))
    (he : ∀ x, (∀ i, x i ∈ U i) → q.map (MvPolynomial.eval x) = f x * g x)
    (a : ι → ℂ) (ha : ∀ i, a i ∈ U i)
    (hp : 0 < (f a).natDegree ∧ 0 < (g a).natDegree) : False := by
  obtain ⟨F, hF⟩ := recover_factor U hu f r (fun x hx => (hd x hx).1) fun n => (hg n).1
  obtain ⟨G, hG⟩ := recover_factor U hu g r (fun x hx => (hd x hx).2) fun n => (hg n).2
  have product : q = F * G := by
    apply Polynomial.ext
    intro n
    apply MvPolynomial.funext_set U hu
    intro x hx
    have h : ∀ i, x i ∈ U i := fun i => hx i (mem_univ _)
    rw [← coeff_map, ← coeff_map, Polynomial.map_mul, hF x h, hG x h, he x h]
  rcases hq.isUnit_or_isUnit product with h | h
  · apply not_isUnit_of_natDegree_pos _ hp.1
    rw [← hF a ha]
    exact h.map (Polynomial.mapRingHom (MvPolynomial.eval a))
  · apply not_isUnit_of_natDegree_pos _ hp.2
    rw [← hG a ha]
    exact h.map (Polynomial.mapRingHom (MvPolynomial.eval a))

end MMPCheck
