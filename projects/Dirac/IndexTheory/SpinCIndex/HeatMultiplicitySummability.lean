import IndexTheory.Analysis.HeatSummabilityOfCounting

/-!
# Heat summability with explicit eigenvalue multiplicities

Ayush's polynomial-counting theorem applies to individual spectral modes.
This adapter groups those modes by a real rate and its supplied finite
multiplicity. The counting bound is on the actual dependent sum of modes,
so it counts multiplicities rather than only distinct eigenvalues.

For the spinor application the multiplicity must be identified with a genuine
finite-dimensional spectral eigenspace. This theorem does not prove geometric
counting bounds or construct an operator's heat kernel.
-/

noncomputable section
open scoped BigOperators

namespace Real

/-- Polynomial bounds for the number of modes, with multiplicity, imply
absolute convergence of the multiplicity-weighted heat sum. -/
theorem summable_exp_mul_multiplicity_of_polynomial_count
    (multiplicity : ℝ → ℕ)
    (hrate : ∀ r, multiplicity r ≠ 0 → 0 ≤ r)
    (hfinite : ∀ L : ℝ, {i : Σ r : ℝ, Fin (multiplicity r) | i.1 ≤ L}.Finite)
    (K : ℝ) (p : ℕ)
    (hcount : ∀ L : ℝ, 0 ≤ L →
      (Nat.card {i : Σ r : ℝ, Fin (multiplicity r) | i.1 ≤ L} : ℝ) ≤
        K * (L + 1) ^ p)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun r : ℝ => Real.exp (-t * r) * (multiplicity r : ℝ)) := by
  have hmode : ∀ i : Σ r : ℝ, Fin (multiplicity r), 0 ≤ i.1 := by
    intro i
    apply hrate i.1
    exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.2.val) i.2.isLt)
  have hs := summable_exp_neg_mul_of_polynomial_count
    (fun i : Σ r : ℝ, Fin (multiplicity r) => i.1) hmode hfinite K p hcount ht
  simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_comm] using hs.sigma

end Real
