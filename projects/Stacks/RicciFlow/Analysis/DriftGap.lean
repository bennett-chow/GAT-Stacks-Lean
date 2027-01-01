/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.LaplacianRules

/-! # A gap for the weighted Laplacian: the counting step and the Gaussian model

DG Stacks, foundations, `connection-laplacian/drift-gap.html#gap`.

**The counting step.** Let `0 = λ₀ ≤ λ₁ ≤ λ₂ ≤ …` be a nondecreasing sequence of real numbers
(the eigenvalues of a weighted Laplacian, counted with multiplicity), let `n ≥ 1` and `K ∈ ℝ`.
Suppose the sum comparison holds for `k = n + 1` test modes:
`∑_{i=1}^{n+1} λ_{⌊(i-1)/n⌋} ≤ 2 ∑_{i=1}^{n+1} (λᵢ - K)`.
For `1 ≤ i ≤ n` the index `⌊(i-1)/n⌋` is `0`, and for `i = n + 1` it is `1`, so the left side
is exactly `λ₁`. Each `λᵢ` on the right is at most `λ_{n+1}`, so the right side is at most
`2(n+1)(λ_{n+1} - K)`. Hence (`gap_of_sum_comparison`)
`λ_{n+1} ≥ K + λ₁ / (2(n+1))`,
and when also `λ₁ ≥ K` (`gap_of_sum_comparison_mul`), `λ_{n+1} ≥ K (1 + 1/(2(n+1)))`.
Keeping the `i = 1` term separate gives `λ_{n+1} ≥ K + K/(2n+1)` with no hypothesis on `λ₁`
(`gap_of_sum_comparison_split`). The sum comparison itself is an analytic input, not proved here.
The floor index matters: with only `k = n` test modes every index `⌊(i-1)/n⌋` is `0`, the left
side vanishes, and one gets only `λₙ ≥ K` (`le_of_sum_comparison_self`).

**The Gaussian model.** On a finite-dimensional real inner product space `E` take the weight
`ψ(x) = ‖x‖²/2`, so `∇²ψ = I` and the Bakry–Émery bound holds with `K = 1` on flat space. The
drift Laplacian with nonnegative spectrum is the Ornstein–Uhlenbeck operator
`L f = -Δf + ⟪x, ∇f⟫`, written here as `-Δ f x + Df(x) x` with `Δ` Mathlib's Laplacian (trace of
the Hessian). We check operator identities for low Hermite polynomials:

* `L ⟪·, a⟫ = ⟪·, a⟫` for every `a` (`ou_inner`): every linear function solves `L f = f`, and
  every nonzero one is an eigenfunction with eigenvalue `1 = K`;
* `L (⟪·, a⟫⟪·, c⟫) = 2 ⟪·, a⟫⟪·, c⟫` when `⟪a, c⟫ = 0` (`ou_inner_mul_inner`); the product
  vanishes identically when `a = 0` or `c = 0`, and is otherwise an eigenfunction;
* `L (⟪·, a⟫² - 1) = 2 (⟪·, a⟫² - 1)` when `‖a‖ = 1` (`ou_inner_sq_sub_one`).

Exhibiting these solutions does not exclude further eigenfunctions or intervening eigenvalues.
That the Gaussian spectrum is `λ₁ = … = λₙ = 1` and `λ_{n+1} = 2`, with these multiplicities,
comes from the full Hermite spectrum, which is not proved here. Granting it, the bound
`1 + 1/(2n+1)` is well below `2`, and the `k = n` bound `λₙ ≥ K` is attained.
-/

open Laplacian

namespace RicciFlow.Analysis.DriftGap

/-! ### The counting step -/

/-- With `n ≥ 1` and `1 ≤ i ≤ n + 1`, the floor index `(i - 1) / n` (natural-number division)
is `0` for `i ≤ n` and `1` for `i = n + 1`, so the floor sum over `n + 1` modes equals `λ₁`
once `λ₀ = 0`. -/
theorem sum_floor_index_succ (lam : ℕ → ℝ) (h0 : lam 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 (n + 1), lam ((i - 1) / n) = lam 1 := by
  rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel, Nat.div_self (by omega)]
  have hz : ∀ i ∈ Finset.Icc 1 n, lam ((i - 1) / n) = 0 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Nat.div_eq_of_lt (by omega), h0]
  rw [Finset.sum_eq_zero hz, zero_add]

/-- With `n ≥ 1` and `1 ≤ i ≤ n`, every floor index `(i - 1) / n` is `0`, so the floor sum over
`n` modes vanishes once `λ₀ = 0`. -/
theorem sum_floor_index_self (lam : ℕ → ℝ) (h0 : lam 0 = 0) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, lam ((i - 1) / n) = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  rw [Nat.div_eq_of_lt (by omega), h0]

/-- For a nondecreasing sequence, `∑_{i=1}^{m} (λᵢ - K) ≤ m (λₘ - K)`: each term is at most
the last. -/
theorem sum_sub_le_card_mul (lam : ℕ → ℝ) (hmono : Monotone lam) (m : ℕ) (K : ℝ) :
    ∑ i ∈ Finset.Icc 1 m, (lam i - K) ≤ m * (lam m - K) := by
  calc ∑ i ∈ Finset.Icc 1 m, (lam i - K) ≤ ∑ _i ∈ Finset.Icc 1 m, (lam m - K) :=
        Finset.sum_le_sum fun i hi => by
          rw [Finset.mem_Icc] at hi
          linarith [hmono hi.2]
    _ = m * (lam m - K) := by simp [mul_sub]

/-- **The gap from the sum comparison** (`drift-gap#gap`). Let `λ : ℕ → ℝ` be nondecreasing
with `λ₀ = 0` (the bottom eigenvalue of the weighted Laplacian, with eigenfunction `1`), let
`n ≥ 1` and `K ∈ ℝ`. If the sum comparison with `n + 1` test modes holds,
`∑_{i=1}^{n+1} λ_{⌊(i-1)/n⌋} ≤ 2 ∑_{i=1}^{n+1} (λᵢ - K)`, then `λ_{n+1} ≥ K + λ₁ / (2(n+1))`.

The hypothesis `λ₀ = 0` and `n ≥ 1` make the left side equal to `λ₁`; monotonicity bounds the
right side by `2(n+1)(λ_{n+1} - K)`. No sign condition on `K` is needed. -/
theorem gap_of_sum_comparison (lam : ℕ → ℝ) (hmono : Monotone lam) (h0 : lam 0 = 0) {n : ℕ}
    (hn : 1 ≤ n) (K : ℝ)
    (hsum : ∑ i ∈ Finset.Icc 1 (n + 1), lam ((i - 1) / n) ≤
      2 * ∑ i ∈ Finset.Icc 1 (n + 1), (lam i - K)) :
    K + lam 1 / (2 * ((n : ℝ) + 1)) ≤ lam (n + 1) := by
  rw [sum_floor_index_succ lam h0 hn] at hsum
  have hle := sum_sub_le_card_mul lam hmono (n + 1) K
  push_cast at hle
  have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  rw [← sub_nonneg]
  have key : lam 1 / (2 * ((n : ℝ) + 1)) ≤ lam (n + 1) - K := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

/-- **The gap in multiplicative form.** Under the hypotheses of `gap_of_sum_comparison` and
`λ₁ ≥ K` (the first nonzero eigenvalue is at least the Bakry–Émery constant), one gets
`λ_{n+1} ≥ K (1 + 1/(2(n+1)))`. The extra hypothesis `K ≤ λ₁` replaces `λ₁` by `K` in the
improvement term. -/
theorem gap_of_sum_comparison_mul (lam : ℕ → ℝ) (hmono : Monotone lam) (h0 : lam 0 = 0)
    {n : ℕ} (hn : 1 ≤ n) (K : ℝ) (h1 : K ≤ lam 1)
    (hsum : ∑ i ∈ Finset.Icc 1 (n + 1), lam ((i - 1) / n) ≤
      2 * ∑ i ∈ Finset.Icc 1 (n + 1), (lam i - K)) :
    K * (1 + 1 / (2 * ((n : ℝ) + 1))) ≤ lam (n + 1) := by
  have hg := gap_of_sum_comparison lam hmono h0 hn K hsum
  have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have : K / (2 * ((n : ℝ) + 1)) ≤ lam 1 / (2 * ((n : ℝ) + 1)) :=
    div_le_div_of_nonneg_right h1 hpos.le
  calc K * (1 + 1 / (2 * ((n : ℝ) + 1))) = K + K / (2 * ((n : ℝ) + 1)) := by ring
    _ ≤ lam (n + 1) := by linarith

/-- **The gap with the first term kept separate.** Under the hypotheses of
`gap_of_sum_comparison`, keeping the `i = 1` term on the right separate gives
`λ₁ ≤ 2(λ₁ - K) + 2n(λ_{n+1} - K)`, hence `2(n+1)K ≤ λ₁ + 2nλ_{n+1} ≤ (2n+1)λ_{n+1}` and
`λ_{n+1} ≥ K + K/(2n+1)`. No hypothesis `λ₁ ≥ K` is needed. For `K > 0` this improves the
bound `K (1 + 1/(2(n+1)))` of `gap_of_sum_comparison_mul`. Suggested by Codex in the review
of #369. -/
theorem gap_of_sum_comparison_split (lam : ℕ → ℝ) (hmono : Monotone lam) (h0 : lam 0 = 0)
    {n : ℕ} (hn : 1 ≤ n) (K : ℝ)
    (hsum : ∑ i ∈ Finset.Icc 1 (n + 1), lam ((i - 1) / n) ≤
      2 * ∑ i ∈ Finset.Icc 1 (n + 1), (lam i - K)) :
    K + K / (2 * (n : ℝ) + 1) ≤ lam (n + 1) := by
  rw [sum_floor_index_succ lam h0 hn] at hsum
  have hmem : 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  rw [← Finset.add_sum_erase _ _ hmem] at hsum
  have hcard : ((Finset.Icc 1 (n + 1)).erase 1).card = n := by
    rw [Finset.card_erase_of_mem hmem, Nat.card_Icc]
    omega
  have hle : ∑ i ∈ (Finset.Icc 1 (n + 1)).erase 1, (lam i - K) ≤ n * (lam (n + 1) - K) := by
    have h := Finset.sum_le_card_nsmul ((Finset.Icc 1 (n + 1)).erase 1) (fun i => lam i - K)
      (lam (n + 1) - K) fun i hi => by
        have hi' := (Finset.mem_Icc.1 (Finset.mem_of_mem_erase hi)).2
        linarith [hmono hi']
    rwa [hcard, nsmul_eq_mul] at h
  have h1 : lam 1 ≤ lam (n + 1) := hmono (by omega)
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have key : 2 * ((n : ℝ) + 1) * K ≤ (2 * n + 1) * lam (n + 1) := by nlinarith
  calc K + K / (2 * (n : ℝ) + 1) = 2 * ((n : ℝ) + 1) * K / (2 * n + 1) := by
        field_simp
        ring
    _ ≤ lam (n + 1) := by
        rw [div_le_iff₀ hpos]
        linarith

/-- **With only `n` test modes nothing beyond `λₙ ≥ K` follows.** If the sum comparison holds
with `k = n` modes, `∑_{i=1}^{n} λ_{⌊(i-1)/n⌋} ≤ 2 ∑_{i=1}^{n} (λᵢ - K)`, then the left side
is `n λ₀ = 0`, and monotonicity gives `λₙ ≥ K`. On the Gaussian (`K = 1`,
`λ₁ = … = λₙ = 1`) this is an equality, so no improvement is possible at `k = n`. -/
theorem le_of_sum_comparison_self (lam : ℕ → ℝ) (hmono : Monotone lam) (h0 : lam 0 = 0)
    {n : ℕ} (hn : 1 ≤ n) (K : ℝ)
    (hsum : ∑ i ∈ Finset.Icc 1 n, lam ((i - 1) / n) ≤ 2 * ∑ i ∈ Finset.Icc 1 n, (lam i - K)) :
    K ≤ lam n := by
  rw [sum_floor_index_self lam h0 n] at hsum
  have hle := sum_sub_le_card_mul lam hmono n K
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-! ### The Gaussian (Ornstein–Uhlenbeck) model -/

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The linear function `y ↦ ⟪y, a⟫` has derivative `innerSL ℝ a = ⟪a, ·⟫` everywhere. -/
theorem hasFDerivAt_inner_left (a x : E) :
    HasFDerivAt (fun y : E => inner ℝ y a) (innerSL ℝ a) x := by
  have h : (fun y : E => inner ℝ y a) = fun y => innerSL ℝ a y := by
    funext y
    rw [innerSL_apply_apply, real_inner_comm]
  rw [h]
  exact (innerSL ℝ a).hasFDerivAt

/-- A linear function is harmonic: `Δ ⟪·, a⟫ = 0`, since its derivative is constant. -/
theorem laplacian_inner_left (a x : E) : Δ (fun y : E => inner ℝ y a) x = 0 := by
  have h : fderiv ℝ (fun y : E => inner ℝ y a) = fun _ => innerSL ℝ a :=
    funext fun y => (hasFDerivAt_inner_left a y).fderiv
  rw [RicciFlow.Analysis.LaplacianRules.laplacian_eq_sum_fderiv_fderiv
    (stdOrthonormalBasis ℝ E), h]
  simp

/-- The gradient of `y ↦ ⟪y, a⟫` is the constant vector `a`. -/
theorem gradient_inner_left (a x : E) : gradient (fun y : E => inner ℝ y a) x = a := by
  refine ext_inner_right ℝ fun v => ?_
  rw [← RicciFlow.Analysis.LaplacianRules.fderiv_apply_eq_inner_gradient,
    (hasFDerivAt_inner_left a x).fderiv, innerSL_apply_apply]

omit [FiniteDimensional ℝ E] in
/-- Linear functions are smooth, in particular `C²`. -/
theorem contDiffAt_inner_left (a x : E) : ContDiffAt ℝ 2 (fun y : E => inner ℝ y a) x := by
  have h : (fun y : E => inner ℝ y a) = fun y => innerSL ℝ a y := by
    funext y
    rw [innerSL_apply_apply, real_inner_comm]
  rw [h]
  exact (innerSL ℝ a).contDiff.contDiffAt

/-- **First Hermite modes.** For the Ornstein–Uhlenbeck operator `L f = -Δf + ⟪x, ∇f⟫` (the
drift Laplacian of the Gaussian weight `ψ = ‖x‖²/2`, sign chosen so the spectrum is
nonnegative), every linear function solves `L f = f`: `L ⟪·, a⟫ = ⟪·, a⟫`. Every nonzero
one (`a ≠ 0`) is an eigenfunction with eigenvalue `1`. The Laplacian term vanishes and the drift
term returns the function. No condition on `a` is needed for the identity. -/
theorem ou_inner (a x : E) :
    -Δ (fun y : E => inner ℝ y a) x + fderiv ℝ (fun y : E => inner ℝ y a) x x = inner ℝ x a := by
  rw [laplacian_inner_left, (hasFDerivAt_inner_left a x).fderiv, innerSL_apply_apply,
    real_inner_comm]
  simp

/-- **Second Hermite modes, mixed.** If `⟪a, c⟫ = 0`, then
`L (⟪·, a⟫⟪·, c⟫) = 2 ⟪·, a⟫⟪·, c⟫`. In general `Δ(⟪·, a⟫⟪·, c⟫) = 2⟪a, c⟫` by the product
rule, and the drift term is `2⟪x, a⟫⟪x, c⟫`; orthogonality removes the constant. -/
theorem ou_inner_mul_inner {a c : E} (hac : inner ℝ a c = 0) (x : E) :
    -Δ (fun y : E => inner ℝ y a * inner ℝ y c) x +
        fderiv ℝ (fun y : E => inner ℝ y a * inner ℝ y c) x x =
      2 * (inner ℝ x a * inner ℝ x c) := by
  rw [RicciFlow.Analysis.LaplacianRules.laplacian_mul (contDiffAt_inner_left a x)
    (contDiffAt_inner_left c x), laplacian_inner_left, laplacian_inner_left,
    gradient_inner_left, gradient_inner_left, hac,
    ((hasFDerivAt_inner_left a x).fun_mul (hasFDerivAt_inner_left c x)).fderiv]
  simp only [innerSL_apply_apply, smul_eq_mul, Pi.add_apply,
    FunLike.coe_add, FunLike.coe_smul, Pi.smul_apply]
  rw [real_inner_comm a x, real_inner_comm c x]
  ring

/-- **Second Hermite mode, diagonal.** If `‖a‖ = 1`, then
`L (⟪·, a⟫² - 1) = 2 (⟪·, a⟫² - 1)`. By the chain rule `Δ(⟪·, a⟫²) = 2‖a‖² = 2`, and the
drift term is `2⟪x, a⟫²`; the unit length of `a` makes the constant `-1` the right shift. -/
theorem ou_inner_sq_sub_one {a : E} (ha : ‖a‖ = 1) (x : E) :
    -Δ (fun y : E => (inner ℝ y a ^ 2 - 1 : ℝ)) x +
        fderiv ℝ (fun y : E => (inner ℝ y a ^ 2 - 1 : ℝ)) x x =
      2 * (inner ℝ x a ^ 2 - 1) := by
  have hφ : ContDiffAt ℝ 2 (fun t : ℝ => t ^ 2 - 1) (inner ℝ x a) := by fun_prop
  have hd : deriv (fun t : ℝ => t ^ 2 - 1) = fun t => 2 * t := by
    funext t
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) ((2 : ℕ) * t ^ (2 - 1)) t :=
      (hasDerivAt_pow 2 t).sub_const 1
    rw [h1.deriv]
    push_cast
    ring
  have hcomp : (fun y : E => (inner ℝ y a ^ 2 - 1 : ℝ)) =
      (fun t : ℝ => t ^ 2 - 1) ∘ fun y : E => inner ℝ y a := rfl
  rw [(((hasFDerivAt_inner_left a x).pow 2).sub_const 1).fderiv, hcomp,
    RicciFlow.Analysis.LaplacianRules.laplacian_comp (f := fun y : E => inner ℝ y a) (x := x)
      hφ (contDiffAt_inner_left a x),
    laplacian_inner_left, gradient_inner_left, hd, ha]
  simp only [innerSL_apply_apply, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply]
  rw [real_inner_comm a x]
  have hdd : ∀ s : ℝ, deriv (fun t : ℝ => 2 * t) s = 2 := fun s => by simp
  rw [hdd]
  push_cast
  ring

end Gaussian

end RicciFlow.Analysis.DriftGap
