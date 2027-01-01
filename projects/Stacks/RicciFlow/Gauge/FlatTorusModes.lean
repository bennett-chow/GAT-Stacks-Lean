/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Fourier modes of the flat Dirac family on the four-torus, and the reversed projective plane

Source page: `gauge-theory/donaldson/spin-c.html` ("From a self-intersection to a Dirac index"),
the items `#mode-calculation` and `#least-mode` (the flat-torus figure) and `#example`.

**Flat torus.** On `ℝ⁴/ℤ⁴` with the flat connections `∂_{x_j} + π i t δ_{1j}`, the page computes
that a Fourier mode with frequencies `(n, r)`, `n ∈ ℤ`, `r ∈ ℤ³`, is an eigenvector of `D_{A_t}²`
with eigenvalue `π² ((2n + t)² + 4|r|²)`. Taking that formula as given (the Fourier calculation,
completeness and the Clifford relations are not proved here), the arithmetic of the figure is:
* some mode has `(2n + t)² ≤ 1` (`exists_mode_le_one`, with `n` the integer nearest `-t/2`);
* for `|t| ≤ 2` every `|n| ≥ 2` gives at least `4` (`far_modes_ge_four`), so only `n = 1, 0, -1`
  can give the minimum there;
* all eigenvalues are positive exactly when `t` is not an even integer (`eigen_pos_iff`);
* for `t = 2m` the only zero frequency is `n = -m`, `r = 0` (`zero_mode_iff`);
* at `t = 1` the least value of `(2n + 1)²` is `1`, attained exactly at `n = 0` and `n = -1`
  (`least_at_one`): two modes tie and the minimum is strictly positive.
That the index is `0` in each case, and the kernel dimensions, are not proved here.

**Reversed projective plane.** With the orientation reversed, the generator `u` has `u² = -1`. A
vector `a u` is characteristic, `(a u)·(x u) ≡ (x u)² (mod 2)` for all `x`, exactly when `a` is odd
(`characteristic_rank_one`; the sign of the form does not matter mod 2). For `c = (2m + 1)u`,
`n = 1` and `B(c, c) = (2m + 1)²`, the index formula `8k = n - B(c, c)` gives `k = -m(m + 1)/2`,
which is `≤ 0` and vanishes exactly for `m = 0, -1` (`reversed_plane_index`). The index formula
itself is not proved here.
-/

namespace RicciFlow.Gauge.FlatTorusModes

/-- **The least eigenvalue is at most `π²`.** For every real `t` some integer `n` has
`(2n + t)² ≤ 1`: take `n` nearest to `-t/2`, so `|2n + t| = 2|n - (-t/2)| ≤ 1`. -/
theorem exists_mode_le_one : ∀ t : ℝ, ∃ n : ℤ, (2 * n + t) ^ 2 ≤ 1 := by
  intro t
  refine ⟨round (-t / 2), ?_⟩
  have h := abs_sub_round (-t / 2)
  rw [abs_le] at h
  nlinarith [h.1, h.2]

/-- **Far modes.** If `|t| ≤ 2` and `|n| ≥ 2`, then `|2n + t| ≥ 2|n| - |t| ≥ 2`, so
`(2n + t)² ≥ 4`. -/
theorem far_modes_ge_four : ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℤ, 2 ≤ |n| → 4 ≤ (2 * n + t) ^ 2 := by
  intro t ht n hn
  have hn' : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn
  have h2 : 2 ≤ |2 * (n : ℝ) + t| := by
    have := abs_sub_abs_le_abs_sub (2 * (n : ℝ)) (-t)
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_two] at this
    linarith
  nlinarith [sq_abs (2 * (n : ℝ) + t), abs_nonneg (2 * (n : ℝ) + t)]

/-- **When is there a zero eigenvalue?** Every value `(2n + t)² + 4|r|²` with `n ∈ ℤ`, `r ∈ ℤ³`
is positive exactly when `t` is not an even integer: a zero needs `r = 0` and `t = -2n`. -/
theorem eigen_pos_iff : ∀ t : ℝ,
    (∀ (n : ℤ) (r : Fin 3 → ℤ), 0 < (2 * n + t) ^ 2 + 4 * ∑ j, (r j : ℝ) ^ 2) ↔
      ∀ m : ℤ, t ≠ 2 * m := by
  intro t
  constructor
  · intro h m hm
    have := h (-m) 0
    simp [hm] at this
  · intro h n r
    have hs : 0 ≤ ∑ j, (r j : ℝ) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    rcases (sq_nonneg (2 * (n : ℝ) + t)).lt_or_eq with hlt | heq
    · linarith
    · exfalso
      have h0 : 2 * (n : ℝ) + t = 0 := by
        have := heq.symm
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      exact h (-n) (by push_cast; linarith)

/-- **The zero frequency is unique.** For `t = 2m`, `(2n + 2m)² + 4|r|² = 0` exactly when
`n = -m` and `r = 0`. -/
theorem zero_mode_iff : ∀ (m n : ℤ) (r : Fin 3 → ℤ),
    (2 * n + 2 * m : ℝ) ^ 2 + 4 * ∑ j, (r j : ℝ) ^ 2 = 0 ↔ n = -m ∧ r = 0 := by
  intro m n r
  have hs : 0 ≤ ∑ j, (r j : ℝ) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hq := sq_nonneg (2 * (n : ℝ) + 2 * m)
  constructor
  · intro h
    have h1 : (2 * (n : ℝ) + 2 * m) ^ 2 = 0 := by linarith
    have h2 : ∑ j, (r j : ℝ) ^ 2 = 0 := by linarith
    have h1' : (n : ℝ) = -m := by
      have := pow_eq_zero_iff (two_ne_zero) |>.mp h1
      linarith
    refine ⟨by exact_mod_cast h1', ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _] at h2
    funext j
    have := h2 j (Finset.mem_univ j)
    simpa using this
  · rintro ⟨rfl, rfl⟩
    simp

/-- **The tie at `t = 1`.** For every integer `n`, `(2n + 1)² ≥ 1`, with equality exactly for
`n = 0` and `n = -1`, since `2n + 1` is an odd integer. -/
theorem least_at_one : ∀ n : ℤ,
    1 ≤ (2 * n + 1 : ℝ) ^ 2 ∧ ((2 * n + 1 : ℝ) ^ 2 = 1 ↔ n = 0 ∨ n = -1) := by
  intro n
  have key : (2 * (n : ℝ) + 1) ^ 2 = ((2 * n + 1) ^ 2 : ℤ) := by push_cast; ring
  rw [key]
  constructor
  · have : (1 : ℤ) ≤ (2 * n + 1) ^ 2 := by
      rcases le_or_gt 0 n with h | h <;> nlinarith
    exact_mod_cast this
  · constructor
    · intro h
      have h' : (2 * n + 1) ^ 2 = (1 : ℤ) := by exact_mod_cast h
      have h2 : (2 * n) * (2 * n + 2) = 0 := by linear_combination h'
      rcases mul_eq_zero.mp h2 with h3 | h3 <;> omega
    · rintro (rfl | rfl) <;> norm_num

/-- **Characteristic vectors in rank one.** On `ℤ` with the form `±xy`, the vector `a` is
characteristic (`a x ≡ x² (mod 2)` for every `x`) exactly when `a` is odd. Taking `x = 1` gives
the necessity; for odd `a`, `ax - x² = x(a - x)` is even. -/
theorem characteristic_rank_one : ∀ a : ℤ, (∀ x : ℤ, Even (a * x - x * x)) ↔ Odd a := by
  intro a
  constructor
  · intro h
    have := h 1
    simpa [parity_simps] using this
  · intro ha x
    simp [parity_simps, ha]

/-- **The index on the reversed projective plane.** For `c = (2m + 1)u`,
`1 - (2m + 1)² = -4m(m + 1) = 8k` with `k = -m(m + 1)/2` (an integer, since `m(m + 1)` is
even). Moreover `k ≤ 0`, and `k = 0` exactly for `m = 0` or `m = -1`. -/
theorem reversed_plane_index : ∀ m : ℤ,
    1 - (2 * m + 1) ^ 2 = 8 * (-(m * (m + 1) / 2)) ∧ -(m * (m + 1) / 2) ≤ 0 ∧
      (-(m * (m + 1) / 2) = 0 ↔ m = 0 ∨ m = -1) := by
  intro m
  obtain ⟨k, hk⟩ : 2 ∣ m * (m + 1) := (Int.even_mul_succ_self m).two_dvd
  have hdiv : m * (m + 1) / 2 = k := by omega
  rw [hdiv]
  refine ⟨by linear_combination (-4 : ℤ) * hk, ?_, ?_⟩
  · have : 0 ≤ m * (m + 1) := by rcases le_or_gt 0 m with h | h <;> nlinarith
    omega
  · constructor
    · intro h
      have : m * (m + 1) = 0 := by omega
      rcases mul_eq_zero.mp this with h | h
      · left; exact h
      · right; omega
    · rintro (rfl | rfl) <;> omega

end RicciFlow.Gauge.FlatTorusModes
