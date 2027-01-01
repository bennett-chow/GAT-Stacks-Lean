/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The spectral gap in coefficients: Poincaré inequality and heat decay

Source pages: `harmonic-functions/eigenvalues.html#minimum`, `#poincare`, and
`heat.html#decay` of the Differential Geometry Stacks Project.

Let `M` be a closed (compact, without boundary) **connected** Riemannian manifold. Its
Laplacian has eigenvalues `0 = λ₀ < λ₁ ≤ λ₂ ≤ ⋯`, repeated with multiplicity, and an
orthonormal basis of `L²(M)` of eigenfunctions `φⱼ`, where `φ₀ = vol(M)^{-1/2}` is the
normalized constant. Connectedness is what makes `λ₀ = 0` simple, so that `λ₁ > 0`. Without it
the claim fails: on two disjoint copies of one closed connected manifold, the function equal to
`1` on one copy and `-1` on the other has mean zero and zero energy, and heat flow fixes it.
For `f ∈ L²(M)` write `f = ∑ cⱼ φⱼ`. Then `‖f‖² = ∑ cⱼ²` (Parseval), and `c₀ = 0` says that
`f` has mean zero. For `f ∈ H¹(M)` the Dirichlet energy is finite and equals
`‖∇f‖² = ∑ λⱼ cⱼ²`. The heat flow multiplies `cⱼ` by `e^{-λⱼ t}`. This file proves the three
consequences in this coefficient model.

* `poincare_best_constant`: `λ₁ ∑ cⱼ² ≤ ∑ λⱼ cⱼ²` (the Poincaré inequality for mean-zero
  functions, with constant `λ₁`).
* `poincare_eq_iff`: equality holds exactly when `cⱼ = 0` for every `j` with `λⱼ > λ₁`,
  that is, when `f` lies in the first eigenspace. Since that eigenspace is nonzero, the
  constant `λ₁` cannot be improved.
* `heat_decay`: for `t ≥ 0`, the series `∑ e^{-2λⱼ t} cⱼ²` converges and is at most
  `e^{-2λ₁ t} ∑ cⱼ²`. Let `u(t)` be the heat solution with `u(0) = f` and let `f̄` be the
  mean of `f`, which the heat flow preserves. Applied to `f - f̄`, the bound says
  `‖u(t) - f̄‖ ≤ e^{-λ₁ t} ‖f - f̄‖` in `L²`. This gives convergence to the mean as `t → ∞`
  because `λ₁ > 0`, which uses connectedness.

The proofs compare the series term by term. They use only that `λ` is monotone and that
`c₀ = 0`; the normalization `λ₀ = 0 < λ₁` from the manifold is not needed for these
inequalities, so the statements omit it and apply in particular to that case.

The spectral theorem for the Laplacian on a manifold is **not** part of these statements. It
belongs to the foundations of the project. To apply the coefficient theorems to a function on
`M`, one needs: completeness of the orthonormal expansion, which gives Parseval's identity
`‖f‖² = ∑ cⱼ²` (an orthonormal family alone gives only Bessel's inequality `∑ cⱼ² ≤ ‖f‖²`);
the normalized constant mode `φ₀`, so that `c₀ = 0` means mean zero; and the energy formula
`‖∇f‖² = ∑ λⱼ cⱼ²` for `f ∈ H¹(M)`.
-/

namespace RicciFlow.Analysis.SpectralGap

/-- Termwise Rayleigh comparison. If `λ` is monotone and `c₀ = 0`, then
`λ₁ cⱼ² ≤ λⱼ cⱼ²` for every index `j`: for `j = 0` both sides vanish because `c₀ = 0`,
and for `j ≥ 1` monotonicity gives `λ₁ ≤ λⱼ` while `cⱼ² ≥ 0`. -/
theorem lam_one_mul_sq_le (lam c : ℕ → ℝ) (hmono : Monotone lam) (hc0 : c 0 = 0) (j : ℕ) :
    lam 1 * c j ^ 2 ≤ lam j * c j ^ 2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hc0]
  · exact mul_le_mul_of_nonneg_right (hmono hj) (sq_nonneg _)

/-- **Poincaré inequality with the best constant, in coefficients.**
Here `∑ cⱼ²` models `‖f‖²` and `∑ λⱼ cⱼ²` models the Dirichlet energy `‖∇f‖²` of a
mean-zero function (`c₀ = 0`), with eigenvalues `λ` listed in nondecreasing order.
Then `λ₁ ‖f‖² ≤ ‖∇f‖²`. Monotonicity and `c₀ = 0` give the termwise bound
`lam_one_mul_sq_le`; both summability hypotheses are needed to compare the sums
(an unsummable series has `tsum` equal to `0` by convention). -/
theorem poincare_best_constant (lam c : ℕ → ℝ) (hmono : Monotone lam) (hc0 : c 0 = 0)
    (hs : Summable fun j : ℕ => c j ^ 2) (hsl : Summable fun j : ℕ => lam j * c j ^ 2) :
    lam 1 * ∑' j : ℕ, c j ^ 2 ≤ ∑' j : ℕ, lam j * c j ^ 2 := by
  rw [← hs.tsum_mul_left]
  exact (hs.mul_left _).tsum_le_tsum (lam_one_mul_sq_le lam c hmono hc0) hsl

/-- **Equality in the Poincaré inequality.** Under the hypotheses of
`poincare_best_constant`, `λ₁ ∑ cⱼ² = ∑ λⱼ cⱼ²` holds exactly when `cⱼ = 0` for every `j`
with `λⱼ > λ₁`, i.e. when the function lies in the `λ₁`-eigenspace. The difference of the
two sides is the series of the nonnegative terms `(λⱼ - λ₁) cⱼ²`; it vanishes exactly when
every term vanishes. Monotonicity and `c₀ = 0` give the nonnegativity. -/
theorem poincare_eq_iff (lam c : ℕ → ℝ) (hmono : Monotone lam) (hc0 : c 0 = 0)
    (hs : Summable fun j : ℕ => c j ^ 2) (hsl : Summable fun j : ℕ => lam j * c j ^ 2) :
    (lam 1 * ∑' j : ℕ, c j ^ 2 = ∑' j : ℕ, lam j * c j ^ 2 ↔
      ∀ j : ℕ, lam 1 < lam j → c j = 0) := by
  set d : ℕ → ℝ := fun j => lam j * c j ^ 2 - lam 1 * c j ^ 2 with hd_def
  have hd : Summable d := hsl.sub (hs.mul_left _)
  have hd0 : ∀ j, 0 ≤ d j := fun j => sub_nonneg.2 (lam_one_mul_sq_le lam c hmono hc0 j)
  have hsum : ∑' j, d j = ∑' j : ℕ, lam j * c j ^ 2 - lam 1 * ∑' j : ℕ, c j ^ 2 := by
    rw [hd_def, hsl.tsum_sub (hs.mul_left _), hs.tsum_mul_left]
  have key : lam 1 * ∑' j : ℕ, c j ^ 2 = ∑' j : ℕ, lam j * c j ^ 2 ↔ ∀ j, d j = 0 := by
    have h0 := hasSum_zero_iff_of_nonneg (L := SummationFilter.unconditional ℕ) hd0
    rw [hd.hasSum_iff, hsum] at h0
    have hfun : d = 0 ↔ ∀ j, d j = 0 := funext_iff
    rw [← hfun, ← h0]
    constructor <;> intro h <;> linarith
  rw [key]
  constructor
  · intro h j hj
    have h1 : (lam j - lam 1) * c j ^ 2 = 0 := by
      have := h j
      simp only [hd_def] at this
      linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  · intro h j
    simp only [hd_def]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hc0]
    rcases (hmono hj).lt_or_eq with hlt | heq
    · simp [h j hlt]
    · rw [heq, sub_self]

/-- Termwise heat comparison. For `t ≥ 0`, monotone `λ` and `c₀ = 0`,
`e^{-2λⱼ t} cⱼ² ≤ e^{-2λ₁ t} cⱼ²` for every `j`: for `j = 0` both sides vanish, and for
`j ≥ 1` the bound `λ₁ ≤ λⱼ` together with `t ≥ 0` gives `-2λⱼ t ≤ -2λ₁ t`, and the
exponential is increasing. -/
theorem exp_mul_sq_le (lam c : ℕ → ℝ) (t : ℝ) (hmono : Monotone lam) (hc0 : c 0 = 0)
    (ht : 0 ≤ t) (j : ℕ) :
    Real.exp (-2 * lam j * t) * c j ^ 2 ≤ Real.exp (-2 * lam 1 * t) * c j ^ 2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hc0]
  · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    have h1 : lam 1 ≤ lam j := hmono hj
    nlinarith

/-- **Heat decay to the mean, in coefficients.** The heat flow multiplies the `j`-th
coefficient by `e^{-λⱼ t}`, so `∑ e^{-2λⱼ t} cⱼ²` models the squared `L²` norm at time `t`
of the solution minus its mean (`c₀ = 0`). For `t ≥ 0` this series converges and is at most
`e^{-2λ₁ t} ∑ cⱼ²`. Convergence follows by comparison with the summable series
`e^{-2λ₁ t} cⱼ²` (the terms are nonnegative); the bound is `exp_mul_sq_le`, which uses
`t ≥ 0`, monotonicity and `c₀ = 0`. For `t < 0` the inequality fails in general. -/
theorem heat_decay (lam c : ℕ → ℝ) (t : ℝ) (hmono : Monotone lam) (hc0 : c 0 = 0)
    (hs : Summable fun j : ℕ => c j ^ 2) (ht : 0 ≤ t) :
    Summable (fun j : ℕ => Real.exp (-2 * lam j * t) * c j ^ 2) ∧
      ∑' j : ℕ, Real.exp (-2 * lam j * t) * c j ^ 2 ≤
        Real.exp (-2 * lam 1 * t) * ∑' j : ℕ, c j ^ 2 := by
  have hle := exp_mul_sq_le lam c t hmono hc0 ht
  have hsum : Summable fun j : ℕ => Real.exp (-2 * lam j * t) * c j ^ 2 :=
    Summable.of_nonneg_of_le (fun j => by positivity) hle (hs.mul_left _)
  refine ⟨hsum, ?_⟩
  rw [← hs.tsum_mul_left]
  exact hsum.tsum_le_tsum hle (hs.mul_left _)

end RicciFlow.Analysis.SpectralGap
