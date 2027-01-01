/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.BigOperators

/-! # Fourier weights behind the Sobolev estimates on a four-dimensional box

Source: Differential Geometry Stacks Project, gauge theory, Donaldson's theorem,
`estimates.html` (sections `#interpolate`, `#convolution`, `#products`, `#product-bound`,
`#blocks`, `#critical-example`).

On the box the Sobolev norm of order `s` of a function `u` with Fourier coefficients
`û(k)` is `‖u‖_s² = ∑_k ⟨k⟩^{2s} |û(k)|²`, where `⟨k⟩² = 1 + |k|²`. This file proves
the finite-sum steps of the estimates on that page. A finite index type `ι` stands for a
finite set of frequencies, `w k > 0` for the weight `⟨k⟩²` and `a k` for `|û(k)|`, and

  `sobolevNorm w s a = √(∑_k w_k^s a_k²)`  (real exponent `s`, `Real.rpow`).

* Interpolation: `‖u‖_{(j+l)/2}² ≤ ‖u‖_j ‖u‖_l` and, for `0 ≤ δ ≤ 1`,
  `‖u‖_{j+δ} ≤ ‖u‖_j^{1-δ} ‖u‖_{j+1}^δ` (Cauchy–Schwarz and Hölder).
* Tail bound: on frequencies with `w_k ≥ Λ > 0`, `∑ w_k^j a_k² ≤ ‖u‖_{j+1}² / Λ`.
  With `Λ = 1 + N²` this is the bound `B²/(1 + N²)` used for the compact inclusion.
* Convolution: on a finite additive group, the Cauchy–Schwarz bound for one convolution
  coefficient, the translation identity `∑_n ∑_k U_k² V_{n-k}² = (∑ U²)(∑ V²)`, and the
  resulting bound `∑_n (∑_k K(n,k) U_k V_{n-k})² ≤ C (∑ U²)(∑ V²)` when `∑_k K(n,k)² ≤ C`.
* Two ranges: for `|k| ≤ |l|` in `ℝ^d`, `⟨k+l⟩² ≤ 4⟨l⟩²`, and for `0 ≤ r ≤ t` the
  weight `⟨k+l⟩^{2r}/(⟨k⟩^{2s}⟨l⟩^{2t})` is at most `2^{2r} ⟨k⟩^{-2(s+t-r)}`.
* Blocks: the frequency block `[N, 2N)⁴` has `N⁴` points, and the two-block function with
  coefficients `1/(2N⁴)` has `H²` norm squared at most `17²/2` and value `1` at the origin;
  `L^{-1/2} · L = √L` gives the growth of the sums `u_L(0)` of `L` such blocks.
* The limit `b · v^{1/(2(m+1))} → b` for `v > 0`, used to pass from `L^{2m}` norms to the
  maximum, with `v` the volume of a superlevel set `{|u| > b}` (not of the whole box).

The Fourier transform itself, the passage from `ℤ⁴` to a finite set of frequencies, and the
conclusions about Sobolev spaces on the box are not proved here.
-/

namespace RicciFlow.Gauge.FourierSobolevWeights

/-- The weighted `ℓ²` norm `√(∑_k w_k^s a_k²)` of a coefficient vector `a`.

With `w_k = ⟨k⟩² = 1 + |k|²` and `a_k = |û(k)|` this is the Sobolev norm `‖u‖_s` of order
`s` of a function on the box with finitely many nonzero Fourier coefficients. The exponent
`s` is real and `w_k^s` is `Real.rpow`; it is meaningful when every `w_k > 0`. -/
noncomputable def sobolevNorm {ι : Type*} [Fintype ι] (w : ι → ℝ) (s : ℝ) (a : ι → ℝ) : ℝ :=
  Real.sqrt (∑ k, w k ^ s * a k ^ 2)

/-- The sum inside `sobolevNorm` is nonnegative when the weights are nonnegative. -/
theorem sum_weight_nonneg {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ k, 0 < w k) (s : ℝ)
    (a : ι → ℝ) : 0 ≤ ∑ k, w k ^ s * a k ^ 2 :=
  Finset.sum_nonneg fun k _ => mul_nonneg (Real.rpow_nonneg (hw k).le s) (sq_nonneg _)

/-- Interpolation at the midpoint: `‖u‖_{(j+l)/2}² ≤ ‖u‖_j ‖u‖_l` for all real `j`, `l`.

Since `w_k > 0`, `w_k^{(j+l)/2} a_k² = (w_k^{j/2} a_k)(w_k^{l/2} a_k)`, and the Cauchy–Schwarz
inequality for these two vectors gives the square of the left side at most
`(∑ w^j a²)(∑ w^l a²)`. With `j = 0`, `l = 1` this is the half-derivative bound of
`#interpolate`. -/
theorem sobolevNorm_sq_mid_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ k, 0 < w k)
    (j l : ℝ) (a : ι → ℝ) :
    sobolevNorm w ((j + l) / 2) a ^ 2 ≤ sobolevNorm w j a * sobolevNorm w l a := by
  have half : ∀ (c : ℝ) (k : ι), (w k ^ (c / 2) * a k) ^ 2 = w k ^ c * a k ^ 2 := by
    intro c k
    rw [mul_pow, sq (w k ^ (c / 2)), ← Real.rpow_add (hw k), add_halves]
  have key : ∀ k, w k ^ ((j + l) / 2) * a k ^ 2 =
      (w k ^ (j / 2) * a k) * (w k ^ (l / 2) * a k) := by
    intro k
    rw [add_div, Real.rpow_add (hw k)]
    ring
  unfold sobolevNorm
  rw [Real.sq_sqrt (sum_weight_nonneg w hw _ a), ← Real.sqrt_mul (sum_weight_nonneg w hw _ a)]
  apply Real.le_sqrt_of_sq_le
  simp_rw [key]
  calc (∑ k, (w k ^ (j / 2) * a k) * (w k ^ (l / 2) * a k)) ^ 2
      ≤ (∑ k, (w k ^ (j / 2) * a k) ^ 2) * (∑ k, (w k ^ (l / 2) * a k) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ k, w k ^ j * a k ^ 2) * (∑ k, w k ^ l * a k ^ 2) := by
        simp_rw [half]

/-- `√(x^c) = (√x)^c` for `x ≥ 0` and real `c`. -/
private theorem sqrt_rpow_eq {x : ℝ} (hx : 0 ≤ x) (c : ℝ) :
    Real.sqrt (x ^ c) = Real.sqrt x ^ c := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx, ← Real.rpow_mul hx, mul_comm]

/-- Interpolation between consecutive orders: for `0 ≤ δ ≤ 1`,
`‖u‖_{j+δ} ≤ ‖u‖_j^{1-δ} ‖u‖_{j+1}^δ`.

For `0 < δ < 1` write `w^{j+δ} a² = (w^j a²)^{1-δ} (w^{j+1} a²)^δ` (this uses `w_k > 0`) and
apply Hölder's inequality with the conjugate exponents `1/(1-δ)` and `1/δ`; then take square
roots. The endpoints `δ = 0` and `δ = 1` are equalities. The case `δ = 1/2` is the
choice used in `#absorb`. -/
theorem sobolevNorm_add_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ k, 0 < w k)
    (j δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (a : ι → ℝ) :
    sobolevNorm w (j + δ) a ≤ sobolevNorm w j a ^ (1 - δ) * sobolevNorm w (j + 1) a ^ δ := by
  rcases hδ0.eq_or_lt with rfl | hδpos
  · simp
  rcases hδ1.eq_or_lt with rfl | hδlt
  · simp
  have hA0 : ∀ k, 0 ≤ w k ^ j * a k ^ 2 := fun k =>
    mul_nonneg (Real.rpow_nonneg (hw k).le _) (sq_nonneg _)
  have hB0 : ∀ k, 0 ≤ w k ^ (j + 1) * a k ^ 2 := fun k =>
    mul_nonneg (Real.rpow_nonneg (hw k).le _) (sq_nonneg _)
  have hterm : ∀ k, w k ^ (j + δ) * a k ^ 2 =
      (w k ^ j * a k ^ 2) ^ (1 - δ) * (w k ^ (j + 1) * a k ^ 2) ^ δ := by
    intro k
    have hwk := hw k
    have ha2 := sq_nonneg (a k)
    have e1 : j * (1 - δ) + (j + 1) * δ = j + δ := by ring
    rw [Real.mul_rpow (Real.rpow_nonneg hwk.le _) ha2,
      Real.mul_rpow (Real.rpow_nonneg hwk.le _) ha2, ← Real.rpow_mul hwk.le,
      ← Real.rpow_mul hwk.le, mul_mul_mul_comm, ← Real.rpow_add hwk, e1,
      ← Real.rpow_add' ha2 (show (1 - δ) + δ ≠ 0 by norm_num), sub_add_cancel, Real.rpow_one]
  have hpq : (1 / (1 - δ)).HolderConjugate (1 / δ) :=
    Real.holderConjugate_one_div (by linarith) hδpos (by ring)
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hpq
    (f := fun k => (w k ^ j * a k ^ 2) ^ (1 - δ))
    (g := fun k => (w k ^ (j + 1) * a k ^ 2) ^ δ)
    (fun k _ => Real.rpow_nonneg (hA0 k) _) (fun k _ => Real.rpow_nonneg (hB0 k) _)
  have hfA : ∀ k, ((w k ^ j * a k ^ 2) ^ (1 - δ)) ^ (1 / (1 - δ)) = w k ^ j * a k ^ 2 :=
    fun k => by rw [one_div, Real.rpow_rpow_inv (hA0 k) (sub_pos.2 hδlt).ne']
  have hfB : ∀ k, ((w k ^ (j + 1) * a k ^ 2) ^ δ) ^ (1 / δ) = w k ^ (j + 1) * a k ^ 2 :=
    fun k => by rw [one_div, Real.rpow_rpow_inv (hB0 k) hδpos.ne']
  simp only [hfA, hfB, one_div_one_div] at hH
  have hS : (∑ k, w k ^ (j + δ) * a k ^ 2) ≤
      (∑ k, w k ^ j * a k ^ 2) ^ (1 - δ) * (∑ k, w k ^ (j + 1) * a k ^ 2) ^ δ := by
    simp_rw [hterm]
    exact hH
  have hsA := sum_weight_nonneg w hw j a
  have hsB := sum_weight_nonneg w hw (j + 1) a
  unfold sobolevNorm
  rw [← sqrt_rpow_eq hsA, ← sqrt_rpow_eq hsB, ← Real.sqrt_mul (Real.rpow_nonneg hsA _)]
  exact Real.sqrt_le_sqrt hS

/-- Tail bound: if `w_k ≥ Λ > 0` on a set `S` of frequencies, then
`∑_{k ∈ S} w_k^j a_k² ≤ ‖u‖_{j+1}² / Λ`.

On `S`, `w^j a² · Λ ≤ w^j a² · w = w^{j+1} a²`; the frequencies outside `S` contribute
nonnegative terms to `‖u‖_{j+1}²` (this uses `w_k > 0`). With `Λ = 1 + N²` and
`‖u‖_{j+1} ≤ B` the tail beyond `|k| ≥ N` is at most `B²/(1 + N²)`, the uniform smallness
behind the compact inclusion in `#interpolate`. -/
theorem sum_tail_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ k, 0 < w k)
    (j Λ : ℝ) (hΛ : 0 < Λ) (S : Finset ι) (hS : ∀ k ∈ S, Λ ≤ w k) (a : ι → ℝ) :
    (∑ k ∈ S, w k ^ j * a k ^ 2) ≤ sobolevNorm w (j + 1) a ^ 2 / Λ := by
  unfold sobolevNorm
  rw [Real.sq_sqrt (sum_weight_nonneg w hw _ a), le_div_iff₀ hΛ, Finset.sum_mul]
  calc (∑ k ∈ S, w k ^ j * a k ^ 2 * Λ) ≤ ∑ k ∈ S, w k ^ (j + 1) * a k ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h0 : 0 ≤ w k ^ j * a k ^ 2 :=
          mul_nonneg (Real.rpow_nonneg (hw k).le _) (sq_nonneg _)
        rw [Real.rpow_add (hw k), Real.rpow_one]
        calc w k ^ j * a k ^ 2 * Λ ≤ w k ^ j * a k ^ 2 * w k :=
              mul_le_mul_of_nonneg_left (hS k hk) h0
          _ = w k ^ j * w k * a k ^ 2 := by ring
    _ ≤ ∑ k, w k ^ (j + 1) * a k ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun k _ _ =>
          mul_nonneg (Real.rpow_nonneg (hw k).le _) (sq_nonneg _)

/-- Cauchy–Schwarz for one convolution coefficient on a finite additive group:
`(∑_k K_k U_k V_{n-k})² ≤ (∑_k K_k²)(∑_k U_k² V_{n-k}²)`.

This is `Finset.sum_mul_sq_le_sq_mul_sq` for the vectors `K` and `k ↦ U_k V_{n-k}`. -/
theorem convolution_sq_le {G : Type*} [AddCommGroup G] [Fintype G] (K U V : G → ℝ) (n : G) :
    (∑ k, K k * U k * V (n - k)) ^ 2 ≤ (∑ k, K k ^ 2) * (∑ k, U k ^ 2 * V (n - k) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ K (fun k => U k * V (n - k))
  simpa only [mul_assoc, mul_pow] using h

/-- The translation sum: on a finite additive group,
`∑_n ∑_k U_k² V_{n-k}² = (∑_k U_k²)(∑_l V_l²)`.

For fixed `k`, `n ↦ n - k` is a bijection of the group, so `∑_n V_{n-k}² = ∑_l V_l²`. -/
theorem sum_sum_sq_mul_sq_sub {G : Type*} [AddCommGroup G] [Fintype G] (U V : G → ℝ) :
    (∑ n, ∑ k, U k ^ 2 * V (n - k) ^ 2) = (∑ k, U k ^ 2) * (∑ l, V l ^ 2) := by
  rw [Finset.sum_comm, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight k) _ _ fun n => by simp

/-- The convolution bound: if `∑_k K(n,k)² ≤ C` for every `n`, then
`∑_n (∑_k K(n,k) U_k V_{n-k})² ≤ C (∑_k U_k²)(∑_l V_l²)`.

Each coefficient is bounded by `convolution_sq_le` and the hypothesis on `K`, and the
remaining double sum is evaluated by `sum_sum_sq_mul_sq_sub`. In `#convolution` and
`#product-bound`, `K(n,k)` is the weight of the product estimate, `U` and `V` are the
weighted coefficients of the two factors, and the finite group stands for a finite
truncation of the frequency lattice; that passage is not proved here. -/
theorem sum_convolution_sq_le {G : Type*} [AddCommGroup G] [Fintype G] (K : G → G → ℝ)
    (C : ℝ) (hK : ∀ n, (∑ k, K n k ^ 2) ≤ C) (U V : G → ℝ) :
    (∑ n, (∑ k, K n k * U k * V (n - k)) ^ 2) ≤ C * (∑ k, U k ^ 2) * (∑ l, V l ^ 2) := by
  calc (∑ n, (∑ k, K n k * U k * V (n - k)) ^ 2)
      ≤ ∑ n, C * (∑ k, U k ^ 2 * V (n - k) ^ 2) := by
        refine Finset.sum_le_sum fun n _ => (convolution_sq_le (K n) U V n).trans ?_
        exact mul_le_mul_of_nonneg_right (hK n)
          (Finset.sum_nonneg fun k _ => by positivity)
    _ = C * (∑ k, U k ^ 2) * (∑ l, V l ^ 2) := by
        rw [← Finset.mul_sum, sum_sum_sq_mul_sq_sub, mul_assoc]

/-- The first range estimate: if `|k| ≤ |l|` then `⟨k + l⟩² ≤ 4 ⟨l⟩²`, that is,
`1 + |k + l|² ≤ 4 (1 + |l|²)`.

By the triangle inequality `|k + l| ≤ 2|l|`, so `1 + |k + l|² ≤ 1 + 4|l|² ≤ 4 + 4|l|²`. -/
theorem one_add_norm_add_sq_le {d : ℕ} (k l : EuclideanSpace ℝ (Fin d)) (hkl : ‖k‖ ≤ ‖l‖) :
    1 + ‖k + l‖ ^ 2 ≤ 4 * (1 + ‖l‖ ^ 2) := by
  have h1 : ‖k + l‖ ≤ 2 * ‖l‖ := (norm_add_le k l).trans (by linarith)
  have h2 : ‖k + l‖ ^ 2 ≤ 4 * ‖l‖ ^ 2 := by
    nlinarith [norm_nonneg (k + l), norm_nonneg l]
  linarith

/-- The two-range weight bound behind `#products`: if `|k| ≤ |l|` and `0 ≤ r ≤ t`, then
for every real `s`
`⟨k+l⟩^{2r} / (⟨k⟩^{2s} ⟨l⟩^{2t}) ≤ 2^{2r} ⟨k⟩^{-2(s+t-r)}`.

Here `⟨x⟩² = 1 + |x|²` and all powers are real powers of `1 + |x|²`. The hypothesis
`r ≥ 0` gives `⟨k+l⟩^{2r} ≤ 4^r ⟨l⟩^{2r}` from `one_add_norm_add_sq_le`; the hypothesis
`r ≤ t` makes the exponent of `⟨l⟩^{2(r-t)}` nonpositive, so `⟨l⟩ ≥ ⟨k⟩` gives
`⟨l⟩^{2(r-t)} ≤ ⟨k⟩^{2(r-t)}`. Summability of the right side over `k ∈ ℤ⁴` when
`s + t - r > 2` is not proved here. -/
theorem weight_le_two_range {d : ℕ} (k l : EuclideanSpace ℝ (Fin d)) (hkl : ‖k‖ ≤ ‖l‖)
    (r s t : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) :
    (1 + ‖k + l‖ ^ 2) ^ r / ((1 + ‖k‖ ^ 2) ^ s * (1 + ‖l‖ ^ 2) ^ t) ≤
      (2 : ℝ) ^ (2 * r) * (1 + ‖k‖ ^ 2) ^ (-(s + t - r)) := by
  have hx0 : 0 < 1 + ‖k‖ ^ 2 := by positivity
  have hy0 : 0 < 1 + ‖l‖ ^ 2 := by positivity
  have hz0 : 0 < 1 + ‖k + l‖ ^ 2 := by positivity
  have hxy : 1 + ‖k‖ ^ 2 ≤ 1 + ‖l‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg k) hkl 2
    linarith
  have hXs : 0 < (1 + ‖k‖ ^ 2) ^ s := Real.rpow_pos_of_pos hx0 s
  have hYt : 0 < (1 + ‖l‖ ^ 2) ^ t := Real.rpow_pos_of_pos hy0 t
  have h4 : (2 : ℝ) ^ (2 * r) = 4 ^ r := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    norm_num
  have hZ : (1 + ‖k + l‖ ^ 2) ^ r ≤ 4 ^ r * (1 + ‖l‖ ^ 2) ^ r := by
    rw [← Real.mul_rpow (by norm_num) hy0.le]
    exact Real.rpow_le_rpow hz0.le (one_add_norm_add_sq_le k l hkl) hr
  have hYX : (1 + ‖l‖ ^ 2) ^ (r - t) ≤ (1 + ‖k‖ ^ 2) ^ (r - t) :=
    Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
  have hR : (2 : ℝ) ^ (2 * r) * (1 + ‖k‖ ^ 2) ^ (-(s + t - r)) =
      4 ^ r * (1 + ‖k‖ ^ 2) ^ (r - t) / (1 + ‖k‖ ^ 2) ^ s := by
    rw [h4, show -(s + t - r) = r - t - s by ring, Real.rpow_sub hx0]
    ring
  calc (1 + ‖k + l‖ ^ 2) ^ r / ((1 + ‖k‖ ^ 2) ^ s * (1 + ‖l‖ ^ 2) ^ t)
      ≤ 4 ^ r * (1 + ‖l‖ ^ 2) ^ r / ((1 + ‖k‖ ^ 2) ^ s * (1 + ‖l‖ ^ 2) ^ t) :=
        div_le_div_of_nonneg_right hZ (by positivity)
    _ = 4 ^ r * (1 + ‖l‖ ^ 2) ^ (r - t) / (1 + ‖k‖ ^ 2) ^ s := by
        rw [Real.rpow_sub hy0]
        field_simp
    _ ≤ 4 ^ r * (1 + ‖k‖ ^ 2) ^ (r - t) / (1 + ‖k‖ ^ 2) ^ s := by
        gcongr
    _ = _ := hR.symm

/-- A point of the frequency block: if `N ≤ k_j < 2N` for `j = 1, …, 4`, then
`⟨k⟩² = 1 + ∑_j k_j² ≤ 17 N²`.

Each `k_j² ≤ (2N)² = 4N²`, so `∑_j k_j² ≤ 16 N²`; the block is nonempty only if `N ≥ 1`,
and then `1 ≤ N²`. -/
theorem block_bracket_le (N : ℕ) (k : Fin 4 → ℕ) (hk : ∀ j, N ≤ k j ∧ k j < 2 * N) :
    1 + (∑ j, (k j : ℝ) ^ 2) ≤ 17 * (N : ℝ) ^ 2 := by
  have hN : (1 : ℝ) ≤ N := by
    have := hk 0
    exact_mod_cast (show 1 ≤ N by omega)
  have hj : ∀ j, (k j : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := fun j => by
    have h1 : (k j : ℝ) ≤ 2 * N := by exact_mod_cast (hk j).2.le
    have h0 : (0 : ℝ) ≤ k j := Nat.cast_nonneg _
    nlinarith
  have hsum : (∑ j, (k j : ℝ) ^ 2) ≤ ∑ _j : Fin 4, 4 * (N : ℝ) ^ 2 :=
    Finset.sum_le_sum fun j _ => hj j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    at hsum
  nlinarith

/-- The block `[N, 2N)⁴ ⊂ ℕ⁴` has `N⁴` points. -/
theorem card_block (N : ℕ) :
    (Fintype.piFinset fun _ : Fin 4 => Finset.Ico N (2 * N)).card = N ^ 4 := by
  rw [Fintype.card_piFinset_const, Nat.card_Ico]
  congr 1
  omega

/-- The block example of `#blocks`: the function with Fourier coefficient `1/(2N⁴)` at each
`k` of the block `[N, 2N)⁴` and of its reflection (two blocks of `N⁴` points) has squared
`H²` norm `∑ ⟨k⟩⁴ |û(k)|² ≤ 17²/2`.

Here `⟨k⟩⁴ = (1 + |k|²)²`, the factor `2` counts the two blocks, which contribute equally,
and `block_bracket_le` bounds `⟨k⟩² ≤ 17N²` on the block, so the sum is at most
`2 · N⁴ · (17N²)² / (2N⁴)² = 17²/2`. For `N = 0` the block is empty. -/
theorem block_sobolev_sq_le (N : ℕ) :
    2 * (∑ k ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Ico N (2 * N)),
      (1 + (∑ j, (k j : ℝ) ^ 2)) ^ 2 * (1 / (2 * (N : ℝ) ^ 4)) ^ 2) ≤ 17 ^ 2 / 2 := by
  have hterm : ∀ k ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Ico N (2 * N)),
      (1 + (∑ j, (k j : ℝ) ^ 2)) ^ 2 * (1 / (2 * (N : ℝ) ^ 4)) ^ 2 ≤
        (17 * (N : ℝ) ^ 2) ^ 2 * (1 / (2 * (N : ℝ) ^ 4)) ^ 2 := by
    intro k hk
    rw [Fintype.mem_piFinset] at hk
    have hb := block_bracket_le N k fun j => Finset.mem_Ico.1 (hk j)
    have h0 : (0 : ℝ) ≤ 1 + (∑ j, (k j : ℝ) ^ 2) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hb 2) (sq_nonneg _)
  have h1 := Finset.sum_le_sum hterm
  rw [Finset.sum_const, card_block, nsmul_eq_mul] at h1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h2 : 2 * (((N ^ 4 : ℕ) : ℝ) *
      ((17 * (N : ℝ) ^ 2) ^ 2 * (1 / (2 * (N : ℝ) ^ 4)) ^ 2)) = 17 ^ 2 / 2 := by
    push_cast
    field_simp
  linarith

/-- The value at the origin of the block example: `2 · N⁴ · 1/(2N⁴) = 1`, the sum of the
Fourier coefficients over the two blocks, for `N ≥ 1`. -/
theorem block_value_at_zero (N : ℕ) (hN : 1 ≤ N) :
    2 * ((Fintype.piFinset fun _ : Fin 4 => Finset.Ico N (2 * N)).card : ℝ) *
      (1 / (2 * (N : ℝ) ^ 4)) = 1 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [card_block]
  push_cast
  field_simp

/-- `L^{-1/2} · L = √L` for `L ≥ 0`.

In `#critical-example`, `u_L = L^{-1/2} ∑_{i ≤ L} f_{N_i}` over `L` blocks with disjoint
frequency supports, each with value `1` at the origin; so `u_L(0) = L^{-1/2} · L = √L`, while
the squared norms add to `L^{-1} · L · 17²/2`. Only the identity is proved here. -/
theorem rpow_neg_half_mul_self (L : ℝ) (hL : 0 ≤ L) : L ^ (-(1 : ℝ) / 2) * L = Real.sqrt L := by
  rcases hL.eq_or_lt with rfl | hL'
  · simp
  rw [Real.sqrt_eq_rpow, show (-(1 : ℝ) / 2) = 1 / 2 - 1 by norm_num, Real.rpow_sub hL',
    Real.rpow_one, div_mul_cancel₀ _ hL'.ne']

/-- Passing to the maximum: for `v > 0` and any real `b`, `b · v^{1/(2(m+1))} → b` as
`m → ∞`.

This is the step that turns bounds on `L^{2m}` norms into a bound on the maximum. Let `u` be
continuous, choose `0 < b < ‖u‖_∞`, and let `E = {x | |u(x)| > b}`. By continuity `E` is a
nonempty open set, so its volume `v = vol(E)` is positive. Integrating `|u|^{2m} > b^{2m}` over
`E` gives `b v^{1/(2m)} ≤ ‖u‖_{2m}`. Here `v` is the volume of `E`, not of the whole box: with
the volume of the box the lower bound can fail. For `u(x) = cos(2πx₁)` on the unit torus (volume
`1`) and `b = 3/4 < 1 = ‖u‖_∞`, it would read `3/4 ≤ ‖u‖_2 = √(1/2)`, which is false.
Since `b v^{1/(2m)} → b`, any common upper bound `K` for the norms `‖u‖_{2m}` gives `b ≤ K`; as
`b < ‖u‖_∞` was arbitrary, `‖u‖_∞ ≤ K`. Only the limit is proved here, for every `v > 0`
(written with `m + 1` in place of `m`). -/
theorem tendsto_mul_rpow_inv (b v : ℝ) (hv : 0 < v) :
    Filter.Tendsto (fun m : ℕ => b * v ^ (1 / (2 * ((m : ℝ) + 1)))) Filter.atTop (nhds b) := by
  have hden : Filter.Tendsto (fun m : ℕ => 2 * ((m : ℝ) + 1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num)
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have he : Filter.Tendsto (fun m : ℕ => 1 / (2 * ((m : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa only [one_div, Pi.inv_def] using hden.inv_tendsto_atTop
  have hc : Filter.Tendsto (fun m : ℕ => v ^ (1 / (2 * ((m : ℝ) + 1)))) Filter.atTop
      (nhds (v ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hv.ne').tendsto.comp he
  rw [Real.rpow_zero] at hc
  simpa only [mul_one] using hc.const_mul b

end RicciFlow.Gauge.FourierSobolevWeights
