/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Putting the spheres in one Hilbert space: the algebraic and scalar steps

Source: Differential Geometry Stacks Project, gauge theory, unique continuation,
`unique-continuation/spheres.html` (anchors `#normal`, `#symmetric`, `#elliptic`, `#flat`,
`#absorption`, `#bound`). There one fixes a compact annulus `a ≤ t ≤ d` in a normal ball about
a point `p`, a smooth Dirac operator `D₀`, and a section `u ∈ H¹` on the annulus with
`|D₀ u| ≤ m |u|` almost everywhere, where `m ≥ 0` is bounded (so `D₀ u = 0` is not assumed).
In geodesic polar coordinates, restricting `u` to the spheres of radius `t` (weighted by the
square root of the area density and transported to the fibre at `p`) gives a curve `v(t)` in one
Hilbert space with `v′ = B_t v + f` and `‖f(t)‖ ≤ M ‖v(t)‖`. This file proves the
finite-dimensional and real-variable steps of that reduction. The analytic steps (the
identification of the sphere spaces, the estimate of the error `f` and of the variation `Ḃ_t`)
are not proved here.

* **Solving for the radial derivative** (`#normal`). In `D = C₀ N + T` all four letters lie in
  one ring. Read them first as operators on smooth sections: `D` is `D₀`, `N` is the normal
  derivative `∇_ν`, `T` is the tangential part `Σ_j C_j ∇_{e_j}`, and `C₀ = C(dt)` is Clifford
  multiplication by the unit normal covector, with `C₀² = -1`. Then `N = C₀ T - C₀ D`
  (`normal_eq_iff`). Applying this to `u` gives `∇_ν u = Σ_j C₀ C_j ∇_{e_j} u - C₀ D₀ u`; the
  term `-C₀ D₀ u` is kept as an error of size at most `m |u|`.
* **The leading symbol** (`#symmetric`). If `C₀` and `C = C(ξ)` are skew-adjoint, square to
  `-1` and `-|ξ|²`, and anticommute, then `a = C₀ C` is skew-adjoint with `a² = -|ξ|²`
  (`leadingSymbol_skew_sq`). Conjugating by a unitary `P` (the parallel-transport
  identification of the sphere spaces) keeps both properties (`conj_skew_sq`).
* **Polarization** (`#elliptic`). A linear symbol `a(ξ) = Σ ξ_i a_i` with
  `a(ξ)² = -g(ξ, ξ)` satisfies `a_i a_j + a_j a_i = -2 g_ij` (`anticomm_of_symbol`), so the
  second-order part `Σ c_ij a_i a_j` of `B_t²` equals `-Σ g_ij c_ij` for symmetric `c`
  (`sum_symm_smul_mul`). With `c_ij = ∂_i ∂_j` this is the statement that the second-order
  part of `B_t²` is `-g^{ij} ∂_i ∂_j`; that differential-operator reading is not proved here.
* **The flat check** (`#flat`). In `ℝⁿ` a constant spinor `u` restricted to the sphere of
  radius `t`, weighted by the square root `t^{(n-1)/2}` of the area factor, is
  `v(t) = t^{(n-1)/2} v₀`. Here `v₀` is the constant section with value `u(p)` in the fixed
  space `L²(Σ; S_p, dμ)` over the unit sphere `Σ`, so `‖v₀‖² = |Σ| |u(p)|²` includes the area
  of the unit sphere. The curve solves `v′ = ((n-1)/(2t)) v` (`hasDerivAt_flat`), its mass is
  `H(t) = t^{n-1} ‖v₀‖²` (`norm_sq_flat`), and `H′/H = (n-1)/t` (`logDeriv_flat`). The
  coefficient `(n-1)/(2t)` is at most `(n-1)/(2a)` for `t ≥ a > 0` (`flat_rate_le`).
* **Absorption** (`#absorption`, `#bound`). If `x² ≤ b² + C (x + y) y` then
  `x² ≤ 2 b² + (C² + 2C) y²` (`sq_le_of_absorb`), and for `b, y ≥ 0`,
  `x + y ≤ √2 b + (√(C² + 2C) + 1) y` (`add_le_of_absorb`). The right side is at most
  `A (b + y)` with `A = max(√2, 1 + √(C² + 2C))`. On the page `x = ‖d_Σ w‖`, `y = ‖w‖` and
  `b = ‖B_t w‖`, so `x + y ≤ A (‖B_t w‖ + ‖w‖)`. The page's final constant `C′` is different.
  One first writes `‖Ḃ_t w‖ ≤ C₁ ‖w‖_{H¹} ≤ K (x + y)`, where `K` includes `C₁` and the uniform
  comparison of the metrics `g_t` with the round metric. Then `C′ = K A` is a valid constant in
  `‖Ḃ_t w‖ ≤ C′ (‖B_t w‖ + ‖w‖)`. The scalar lemmas here give no control over `K`; the
  identification of `x`, `b`, `y` with norms of `w` and the bound by `K` are not proved here.
-/

namespace RicciFlow.Gauge.SphereDiracReduction

/-- **Solving the Dirac equation for the normal derivative** (`spheres.html#normal`).

In a ring `R`, let `C₀` satisfy `C₀ * C₀ = -1` (Clifford multiplication by the unit normal).
Then `D = C₀ N + T` holds exactly when `N = C₀ T - C₀ D`. All four entries lie in one ring.
On the page, read them first as operators on smooth sections: `D = D₀`, `N = ∇_ν`,
`T = Σ_j C_j ∇_{e_j}`, and `C₀` is Clifford multiplication by the unit normal covector `dt`.
Multiplying `D₀ = C₀ ∇_ν + Σ_j C_j ∇_{e_j}` on the left by `C₀` and evaluating on `u` gives
`∇_ν u = Σ_j C₀ C_j ∇_{e_j} u - C₀ D₀ u`. The term `-C₀ D₀ u` is kept, because the page assumes
only `|D₀ u| ≤ m |u|`. At a single point `D₀ u`, `∇_ν u` and the tangential part are vectors in
the fibre, and `C₀` acts on them; the same computation then uses `C₀ (C₀ v) = -v`, a module
version not stated in this file. The hypothesis `C₀² = -1` is used in both directions. -/
theorem normal_eq_iff {R : Type*} [Ring R] {C₀ : R} (h : C₀ * C₀ = -1) (D N T : R) :
    D = C₀ * N + T ↔ N = C₀ * T - C₀ * D := by
  constructor
  · rintro rfl
    rw [mul_add, ← mul_assoc, h, neg_one_mul]
    abel
  · rintro rfl
    rw [mul_sub, ← mul_assoc, ← mul_assoc, h, neg_one_mul, neg_one_mul]
    abel

/-- **The leading symbol is skew-adjoint and squares to `-|ξ|²`** (`spheres.html#symmetric`).

Let `A` be a real algebra with an involution `star` (for example complex matrices with the
conjugate transpose). Let `C₀` (Clifford multiplication by the normal) and `C` (by a tangent
covector `ξ`, with `q = |ξ|²`) be skew-adjoint, with `C₀² = -1`, `C² = -q` and
`C₀ C + C C₀ = 0`. Then `a = C₀ C` satisfies `star a = -a` and `a² = -q`.

Skew-adjointness uses `star C₀ = -C₀`, `star C = -C` and the anticommutation:
`star a = star C star C₀ = C C₀ = -C₀ C`. The square uses the anticommutation and both squares:
`C₀ C C₀ C = -C₀ C₀ C C = C C = -q`. -/
theorem leadingSymbol_skew_sq {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] {C₀ C : A}
    {q : ℝ} (h₀ : star C₀ = -C₀) (h₁ : star C = -C) (h₀₀ : C₀ * C₀ = -1)
    (h₁₁ : C * C = -(q • (1 : A))) (hanti : C₀ * C + C * C₀ = 0) :
    star (C₀ * C) = -(C₀ * C) ∧ C₀ * C * (C₀ * C) = -(q • (1 : A)) := by
  have hc : C * C₀ = -(C₀ * C) := eq_neg_of_add_eq_zero_right hanti
  refine ⟨?_, ?_⟩
  · rw [star_mul, h₀, h₁, neg_mul_neg, hc]
  · calc C₀ * C * (C₀ * C) = C₀ * (C * C₀) * C := by simp only [mul_assoc]
      _ = -(C₀ * C₀ * (C * C)) := by rw [hc]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(q • (1 : A)) := by rw [h₀₀, h₁₁, neg_mul_neg, one_mul]

/-- **Unitary conjugation keeps the symbol skew-adjoint with the same square**
(`spheres.html#symmetric`, `#transport`).

If `a` is skew-adjoint with `a² = -q` and `P` is unitary (`star P * P = 1 = P * star P`, the
identification of a sphere space with a fixed one), then `b = star P * a * P` is skew-adjoint
with `b² = -q`. Skew-adjointness uses only `star a = -a`. The square uses `P * star P = 1` to
cancel the middle factor and `star P * P = 1` at the end. -/
theorem conj_skew_sq {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] {a P : A} {q : ℝ}
    (ha : star a = -a) (hsq : a * a = -(q • (1 : A))) (hP₁ : star P * P = 1)
    (hP₂ : P * star P = 1) :
    star (star P * a * P) = -(star P * a * P) ∧
      star P * a * P * (star P * a * P) = -(q • (1 : A)) := by
  refine ⟨?_, ?_⟩
  · rw [star_mul, star_mul, star_star, ha]
    simp only [mul_neg, neg_mul, mul_assoc]
  · calc star P * a * P * (star P * a * P) = star P * a * (P * star P) * a * P := by
          simp only [mul_assoc]
      _ = star P * (a * a) * P := by rw [hP₂, mul_one]; simp only [mul_assoc]
      _ = -(q • (1 : A)) := by
          rw [hsq, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_one, hP₁]

/-- **Polarization of a square** (`spheres.html#elliptic`).

In a real algebra, if `x² = -p`, `y² = -q` and `(x + y)² = -(p + q + 2m)`, then
`x y + y x = -2m`. This is the expansion `(x + y)² = x² + y² + (x y + y x)`. -/
theorem anticomm_of_sq {A : Type*} [Ring A] [Algebra ℝ A] {x y : A} {p q m : ℝ}
    (hx : x * x = -(p • (1 : A))) (hy : y * y = -(q • (1 : A)))
    (hxy : (x + y) * (x + y) = -((p + q + 2 * m) • (1 : A))) :
    x * y + y * x = -((2 * m) • (1 : A)) := by
  have hexp : (x + y) * (x + y) = x * x + y * y + (x * y + y * x) := by
    simp only [add_mul, mul_add]
    abel
  rw [hexp, hx, hy] at hxy
  have h2 : x * y + y * x = -((p + q + 2 * m) • (1 : A)) + p • (1 : A) + q • (1 : A) := by
    rw [← hxy]
    abel
  rw [h2]
  simp only [add_smul]
  abel

/-- The coefficient vector `e_i + e_j` applied to a family `a` gives `a i + a j`. -/
private lemma sum_pair_smul {A : Type*} [Ring A] [Algebra ℝ A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ι → A) (i j : ι) :
    ∑ k, (Pi.single i 1 + Pi.single j 1 : ι → ℝ) k • a k = a i + a j := by
  simp [add_smul, Finset.sum_add_distrib, Pi.single_apply]

/-- The quadratic form `Σ g_kl ξ_k ξ_l` at `ξ = e_i + e_j`. -/
private lemma quad_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ι → ℝ) (i j : ι) :
    ∑ k, ∑ l, g k l * (Pi.single i 1 + Pi.single j 1 : ι → ℝ) k *
      (Pi.single i 1 + Pi.single j 1 : ι → ℝ) l = g i i + g i j + g j i + g j j := by
  simp [Pi.single_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- **The symbol relations from the square of a linear symbol** (`spheres.html#elliptic`).

Let `a(ξ) = Σ_i ξ_i a_i` be a linear symbol with values in a real algebra and let `g` be a
symmetric real matrix (the metric in the chosen frame). If `a(ξ)² = -g(ξ, ξ)` for every
covector `ξ`, then `a_i a_j + a_j a_i = -2 g_ij` for all `i, j`.

Proof: apply the hypothesis at `ξ = e_i`, `ξ = e_j` and `ξ = e_i + e_j`, then polarize
(`anticomm_of_sq`); the symmetry `g_ji = g_ij` turns `g_ij + g_ji` into `2 g_ij`. -/
theorem anticomm_of_symbol {A : Type*} [Ring A] [Algebra ℝ A] {ι : Type*} [Fintype ι]
    (a : ι → A) (g : ι → ι → ℝ) (hg : ∀ i j, g i j = g j i)
    (h : ∀ ξ : ι → ℝ, (∑ i, ξ i • a i) * (∑ i, ξ i • a i) =
      -((∑ i, ∑ j, g i j * ξ i * ξ j) • (1 : A)))
    (i j : ι) : a i * a j + a j * a i = -((2 * g i j) • (1 : A)) := by
  classical
  have hsq : ∀ k, a k * a k = -(g k k • (1 : A)) := by
    intro k
    have hk := h (Pi.single k 1 + Pi.single k 1 : ι → ℝ)
    rw [sum_pair_smul, quad_pair] at hk
    have h4 : (a k + a k) * (a k + a k) = (4 : ℝ) • (a k * a k) := by
      simp only [add_mul, mul_add]
      module
    rw [h4] at hk
    have h4' : (4 : ℝ) • (a k * a k) = (4 : ℝ) • (-(g k k • (1 : A))) := by
      rw [hk, smul_neg, smul_smul]
      congr 2
      ring
    exact smul_right_injective A (by norm_num : (4 : ℝ) ≠ 0) h4'
  have hij := h (Pi.single i 1 + Pi.single j 1 : ι → ℝ)
  rw [sum_pair_smul, quad_pair, hg j i] at hij
  refine anticomm_of_sq (hsq i) (hsq j) ?_
  rw [hij]
  congr 2
  ring

/-- **The second-order part of `B_t²`** (`spheres.html#elliptic`).

Under the hypotheses of `anticomm_of_symbol`, for every symmetric real array `c`,
`Σ_{i,j} c_ij a_i a_j = -(Σ_{i,j} g_ij c_ij)`. Symmetry of `c` lets one replace `a_i a_j` by
`(a_i a_j + a_j a_i)/2 = -g_ij`. With `c_ij = ∂_i ∂_j` this is the page's statement that the
leading part of `B_t²` is `-g^{ij} ∂_i ∂_j`; that operator reading is not proved here. -/
theorem sum_symm_smul_mul {A : Type*} [Ring A] [Algebra ℝ A] {ι : Type*} [Fintype ι]
    (a : ι → A) (g : ι → ι → ℝ) (hg : ∀ i j, g i j = g j i)
    (h : ∀ ξ : ι → ℝ, (∑ i, ξ i • a i) * (∑ i, ξ i • a i) =
      -((∑ i, ∑ j, g i j * ξ i * ξ j) • (1 : A)))
    (c : ι → ι → ℝ) (hc : ∀ i j, c i j = c j i) :
    ∑ i, ∑ j, c i j • (a i * a j) = -((∑ i, ∑ j, g i j * c i j) • (1 : A)) := by
  set S := ∑ i, ∑ j, c i j • (a i * a j) with hS
  have hswap : ∑ i, ∑ j, c i j • (a j * a i) = S := by
    rw [Finset.sum_comm, hS]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hc]
  have key : S + S = -((2 * ∑ i, ∑ j, g i j * c i j) • (1 : A)) := by
    conv_lhs => rhs; rw [← hswap]
    rw [hS, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← smul_add, anticomm_of_symbol a g hg h, smul_neg,
      smul_smul, Finset.sum_neg_distrib, ← Finset.sum_smul, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  calc S = (2 : ℝ)⁻¹ • (S + S) := by
        rw [← two_smul ℝ S, smul_smul]
        norm_num
    _ = -((∑ i, ∑ j, g i j * c i j) • (1 : A)) := by
        rw [key, smul_neg, smul_smul]
        congr 2
        ring

/-- **The flat solution solves `v′ = ((n-1)/(2t)) v`** (`spheres.html#flat`).

For `t > 0` and a vector `v₀` in a real normed space, the curve `v(s) = s^{(n-1)/2} v₀` has
derivative `((n-1)/(2t)) v(t)` at `t`. Here `s^{(n-1)/2}` is the real power, the square root of
the area factor `s^{n-1}` of the sphere of radius `s` in `ℝⁿ`. The hypothesis `t > 0` makes the
power differentiable and gives `t^{r-1} = t^r / t`. -/
theorem hasDerivAt_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) {t : ℝ}
    (ht : 0 < t) (v₀ : E) :
    HasDerivAt (fun s : ℝ => s ^ (((n : ℝ) - 1) / 2) • v₀)
      ((((n : ℝ) - 1) / (2 * t)) • (t ^ (((n : ℝ) - 1) / 2) • v₀)) t := by
  have h1 := (Real.hasDerivAt_rpow_const (p := ((n : ℝ) - 1) / 2) (Or.inl ht.ne')).smul_const v₀
  convert h1 using 1
  rw [smul_smul, Real.rpow_sub_one ht.ne']
  congr 1
  field_simp

/-- **The flat mass** (`spheres.html#flat`).

For `n ≥ 1` and `t > 0`, the mass `H(t) = |v(t)|²` of `v(t) = t^{(n-1)/2} v₀` is
`t^{n-1} |v₀|²`, with `n - 1` a natural-number exponent. The hypothesis `n ≥ 1` makes the
natural subtraction `n - 1` agree with the real number `n - 1`; `t > 0` gives
`(t^{(n-1)/2})² = t^{n-1}`. -/
theorem norm_sq_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) (v₀ : E) :
    ‖t ^ (((n : ℝ) - 1) / 2) • v₀‖ ^ 2 = t ^ (n - 1) * ‖v₀‖ ^ 2 := by
  have hr : ((n : ℝ) - 1) / 2 * ((2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← Real.rpow_natCast (t ^ (((n : ℝ) - 1) / 2)) 2, ← Real.rpow_mul ht.le, hr,
    Real.rpow_natCast]

/-- **The flat logarithmic derivative** (`spheres.html#flat`).

For `t > 0` and `v₀ ≠ 0`, the mass `H(s) = |s^{(n-1)/2} v₀|²` satisfies `H′(t)/H(t) = (n-1)/t`,
the logarithmic derivative of `t^{n-1}`. The derivative is computed as `H′ = 2⟨v, v′⟩` from
`hasDerivAt_flat`; `v₀ ≠ 0` and `t > 0` make `H(t) ≠ 0`. -/
theorem logDeriv_flat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ)
    {t : ℝ} (ht : 0 < t) {v₀ : E} (hv : v₀ ≠ 0) :
    deriv (fun s : ℝ => ‖s ^ (((n : ℝ) - 1) / 2) • v₀‖ ^ 2) t /
      ‖t ^ (((n : ℝ) - 1) / 2) • v₀‖ ^ 2 = ((n : ℝ) - 1) / t := by
  have hd := (hasDerivAt_flat n ht v₀).norm_sq
  rw [HasDerivAt.deriv (f := fun s : ℝ => ‖s ^ (((n : ℝ) - 1) / 2) • v₀‖ ^ 2) hd,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hne : t ^ (((n : ℝ) - 1) / 2) • v₀ ≠ 0 :=
    smul_ne_zero (Real.rpow_pos_of_pos ht _).ne' hv
  have hpos : ‖t ^ (((n : ℝ) - 1) / 2) • v₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  field_simp

/-- **The flat coefficient is bounded on `t ≥ a`** (`spheres.html#flat`).

For `n ≥ 1` and `0 < a ≤ t`, `(n-1)/(2t) ≤ (n-1)/(2a)`. The hypothesis `n ≥ 1` makes the
numerator nonnegative; `0 < a ≤ t` orders the denominators. -/
theorem flat_rate_le (n : ℕ) (hn : 1 ≤ n) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    ((n : ℝ) - 1) / (2 * t) ≤ ((n : ℝ) - 1) / (2 * a) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)

/-- **Absorption, squared form** (`spheres.html#absorption`).

For real `x, y, b, C`, if `x² ≤ b² + C (x + y) y` then `x² ≤ 2 b² + (C² + 2C) y²`.
The cross term is absorbed by `C x y ≤ x²/2 + C² y²/2`, i.e. `(x - C y)² ≥ 0`; no sign
hypotheses are needed. -/
theorem sq_le_of_absorb {x y b C : ℝ} (h : x ^ 2 ≤ b ^ 2 + C * (x + y) * y) :
    x ^ 2 ≤ 2 * b ^ 2 + (C ^ 2 + 2 * C) * y ^ 2 := by
  nlinarith [sq_nonneg (x - C * y)]

/-- **Absorption, linear form** (`spheres.html#bound`).

For real `x, y, b, C` with `b ≥ 0` and `y ≥ 0`, if `x² ≤ b² + C (x + y) y` then
`x + y ≤ √2 b + (√(C² + 2C) + 1) y`. It follows from `sq_le_of_absorb` and
`√(2b² + K y²) ≤ √2 b + √K y` with `K = C² + 2C`; when `K < 0` one has `√K = 0` and `K y² ≤ 0`.
The signs of `b` and `y` make the right side nonnegative. Since `b, y ≥ 0`, the right side is
also at most `A (b + y)` with `A = max(√2, 1 + √(C² + 2C))`. This `A` is not the page's final
constant `C′` in `‖Ḃ_t w‖ ≤ C′ (‖B_t w‖ + ‖w‖)`, which is `K A` for a further constant `K`
(see the module docstring). -/
theorem add_le_of_absorb {x y b C : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y)
    (h : x ^ 2 ≤ b ^ 2 + C * (x + y) * y) :
    x + y ≤ √2 * b + (√(C ^ 2 + 2 * C) + 1) * y := by
  have h1 := sq_le_of_absorb h
  set K := C ^ 2 + 2 * C
  have hK : K ≤ √K ^ 2 := by
    rcases le_total 0 K with hK | hK
    · rw [Real.sq_sqrt hK]
    · nlinarith [sq_nonneg √K]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hR : 0 ≤ √2 * b + √K * y := by positivity
  have hexp : (√2 * b + √K * y) ^ 2 =
      √2 ^ 2 * b ^ 2 + 2 * (√2 * √K * (b * y)) + √K ^ 2 * y ^ 2 := by ring
  have hcross : 0 ≤ √2 * √K * (b * y) := by positivity
  have hKy : K * y ^ 2 ≤ √K ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg y)
  have hsq : x ^ 2 ≤ (√2 * b + √K * y) ^ 2 := by
    rw [hexp, h2]
    linarith
  have hx := (abs_le_of_sq_le_sq' hsq hR).2
  linarith

end RicciFlow.Gauge.SphereDiracReduction
