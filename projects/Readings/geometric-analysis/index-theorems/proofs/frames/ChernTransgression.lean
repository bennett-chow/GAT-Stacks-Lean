import ChernCoefficients

/-! The even-degree part of the moving-frame algebra.
Products of double forms multiply their two exterior factors separately.
On the diagonal bidegrees the two permutation signs cancel. Write x = θ²,
w = c (Fc), p for the tangential curvature and z = p - 2 w.
Then w² = 0. A tangential product of bundle degree 2m vanishes. -/

noncomputable section
namespace IndexTheory.EvenRank
open Finset
variable {A : Type*} [CommRing A] [Algebra ℝ A]

omit [Algebra ℝ A] in
private theorem nil_step (p w : A) (hw : w^2 = 0) (k : ℕ) :
    w * (p - 2*w)^k = w * p^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, pow_succ]
    linear_combination -2 * p^k * hw

/-- Separating off the radial index accounts for both positions in each curvature pair. -/
theorem radial_expansion (p w : A) (hw : w^2 = 0) (k : ℕ) :
    (p-2*w)^(k+1) = p^(k+1) - (2*((k : ℝ)+1)) • (w*(p-2*w)^k) := by
  rw [nil_step p w hw, Algebra.smul_def]
  simp only [map_mul, map_ofNat, map_add, map_one, map_natCast]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k+1), ih, pow_succ p (k+1), pow_succ p k]
    push_cast
    linear_combination (4 * (k+1) * p^k) * hw

/-- Terms after the graded product rule. The second summand differentiates
one of the 2(m-k)-1 copies of θ. -/
def cartanTerm (m k : ℕ) (x z w : A) : A :=
  x^(m-k) * z^k + (2*((m-k-1 : ℕ) : ℝ)+1) • (x^(m-k-1) * (w*z^k))

/-- Each weighted term is a difference of two consecutive curvature contractions. -/
theorem weighted_step {m k : ℕ} (hk : k < m) (x p w : A) (hw : w^2 = 0)
    (ht : x^(m-k-1) * p^(k+1) = 0) :
    coefficient m k • cartanTerm m k x (p-2*w) w =
    coefficient m k • (x^(m-k) * (p-2*w)^k) -
    coefficient m (k+1) • (x^(m-(k+1)) * (p-2*w)^(k+1)) := by
  rw [cartanTerm, smul_add, smul_smul, coefficient_step hk, mul_smul,
    radial_expansion p w hw k, show m-(k+1) = m-k-1 by omega,
    mul_sub, ht, zero_sub, smul_neg, sub_neg_eq_add, mul_smul_comm]

/-- Algebraic transgression. No hypotheses on an exterior derivative or a
sum of angular terms are required. The assumptions are the two relations
in the adapted frame described above. -/
theorem angular_cancellation (m : ℕ) (x p w : A) (hw : w^2 = 0)
    (ht : ∀ i j : ℕ, i + j = m → x^i * p^j = 0) :
    (∑ k ∈ range m, coefficient m k • cartanTerm m k x (p-2*w) w) =
    -(1 / ((2*Real.pi)^m * 2^m * (m.factorial : ℝ))) • (p-2*w)^m := by
  let f := fun k => coefficient m k • (x^(m-k) * (p-2*w)^k)
  have h : ∑ k ∈ range m, coefficient m k • cartanTerm m k x (p-2*w) w =
      ∑ k ∈ range m, (f k - f (k+1)) := by
    refine sum_congr rfl fun k hk => ?_
    have hl := mem_range.mp hk
    exact weighted_step hl x p w hw (ht _ _ (by omega))
  have h0 : x^m = 0 := by simpa using ht m 0 rfl
  rw [h, sum_range_sub']
  simp [f, h0, coefficient_last]

end IndexTheory.EvenRank
