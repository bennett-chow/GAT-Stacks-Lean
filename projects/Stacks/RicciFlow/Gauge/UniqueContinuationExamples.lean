/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Connected.Clopen

/-! # Unique continuation for Dirac spinors: the examples and the scalar steps

Source: Differential Geometry Stacks Project, gauge theory, `unique-continuation/`
(anchors `#zero`, `#unbounded`, `#examples`, `#argument`, `#radius`, `#connected`). The page
proves weak unique continuation: a solution `u` of `|D₀ u| ≤ m |u|` with `m` locally bounded that
vanishes on a nonempty open set vanishes on the whole connected manifold. This file proves the
explicit examples and the real-variable and linear-algebra steps of that page. The theorem
itself (Sobolev spinors, the mass on geodesic spheres, normal coordinates) is not proved here.

Convention: the chiral operator on functions `ℝ² → ℂ` is `∂_x + i ∂_y`, with no factor `1/2`,
as on the page.

* **Zeros of finite order** (`#zero`). For `k : ℕ` the function `(x + i y)^k` has partial
  derivatives `k (x + i y)^(k-1)` in `x` and `i k (x + i y)^(k-1)` in `y`, and the chiral
  combination `∂_x + i ∂_y` of these is zero because `1 + i² = 0` (`chiral_power_solves`).
  For `k ≥ 1` it vanishes at the origin and its modulus is `(√(x² + y²))^k`, so the zero has
  order exactly `k`, not infinite order (`chiral_power_order`).
* **An unbounded coefficient** (`#unbounded`). The function `v(x, y) = max(x, 0)²` (`bump`,
  independent of `y`) has derivative `2 max(x, 0)` at every `x`, including `x = 0`
  (`hasDerivAt_bump`), so it is `C¹` (`contDiff_bump`). Its partial derivative in `y` is zero,
  so `(∂_x + i ∂_y) v = 2 max(x, 0)` (`chiral_bump`). It vanishes for `x ≤ 0` but `v(1) = 1`
  (`bump_vanishes_not_zero`). For `x > 0` the ratio `|(∂_x + i∂_y) v| / |v|` is `2/x`
  (`bump_ratio`). On the circle of radius `t > 0` about `(-1, 0)` every point has
  `x ≤ t - 1` (`circle_le`); for `0 ≤ t ≤ 1` every point has `x ≤ 0`, so `v = 0` there
  (`circle_nonpos`). For `t > 1` the pointwise bound `(2/(t-1)) |v| ≤ |(∂_x + i∂_y) v|` holds on
  the circle, also where `v = 0` (`circle_bound`), and `2/(t-1) → +∞` as `t ↓ 1`
  (`tendsto_circle_ratio`). The ratio `2/x` is not constant on the circle: `2/(t-1)` is its
  sharp lower bound on the arc where `v ≠ 0`, attained at `(t - 1, 0)`. The integrated `L²`
  ratio on circles is not proved here.
* **The adjoint reduction** (`#examples`). On `S₊ × S₋` with the graded operator
  `D₀ (u₊, u₋) = (D⁻ u₋, D⁺ u₊)`, if `D⁻ χ + V⁻ χ = 0` then `u = (0, χ)` has
  `D₀ u = (-V⁻ χ, 0)` and `‖D₀ u‖ ≤ ‖V⁻‖ ‖u‖` (`adjoint_bound`). Lean's norm on a product is the
  maximum of the two norms; with it both sides reduce to `‖V⁻ χ‖` and `‖χ‖`, exactly as with the
  page's Euclidean norm, because one component is zero in each case. This is the pointwise
  algebra at one point; the values `D⁻ χ` are given, not computed from derivatives.
* **The mass lower bound** (`#argument`). If `H > 0` and `H′ = 2 λ H + 2 p` with `|p| ≤ M H`,
  then `(log H)′ = H′/H ≤ 2 λ + 2 M` (`hasDerivAt_log_mass`). If moreover this holds and
  `λ ≤ L` on all of `[t₀, b]`, then `H(t) ≥ H(b) e^{-2(L+M)(b-t)}` for `t ∈ [t₀, b]`
  (`mass_lower_bound`). The bound `λ ≤ L` (the page's `#sign` step) and the positivity of `H` on
  the interval are hypotheses here; the endpoint contradiction is left to the page.
* **One radius and connectedness** (`#radius`, `#connected`). The map
  `(h, v) ↦ (h, h + v)` on `E × E` is a continuous linear equivalence with inverse
  `(h, w) ↦ (h, w - h)` (`expDeriv_equiv`); on the page it is the derivative of
  `(p, ξ) ↦ (p, exp_p ξ)` at `(x, 0)` in a trivialization, and local inversion (not proved here)
  makes that map a local diffeomorphism. If `dist p x < r/2` then `B(x, r/2) ⊆ B(p, r)`
  (`ball_subset_of_dist_lt`). In a connected space an open nonempty set containing its closure is
  everything (`eq_univ_of_closure_subset`).
-/

namespace RicciFlow.Gauge.UniqueContinuationExamples

open Filter Topology Set

/-- **Chiral powers solve the equation** (`#zero`).

For `k : ℕ` and a point `(x, y)`, the function `f = (x + i y)^k` has partial derivative
`k (x + i y)^(k-1)` along the real line through the point in `x`, and `i k (x + i y)^(k-1)` in
`y` (chain rule; the inner derivatives are `1` and `i`). The chiral combination
`∂_x f + i ∂_y f` is `k (x + iy)^(k-1) (1 + i²) = 0`. For `k = 0` both derivatives are `0`. -/
theorem chiral_power_solves (k : ℕ) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => ((s : ℂ) + y * Complex.I) ^ k)
        ((k : ℂ) * ((x : ℂ) + y * Complex.I) ^ (k - 1)) x ∧
      HasDerivAt (fun s : ℝ => ((x : ℂ) + s * Complex.I) ^ k)
        (Complex.I * k * ((x : ℂ) + y * Complex.I) ^ (k - 1)) y ∧
      (k : ℂ) * ((x : ℂ) + y * Complex.I) ^ (k - 1) +
          Complex.I * (Complex.I * k * ((x : ℂ) + y * Complex.I) ^ (k - 1)) = 0 := by
  have hx : HasDerivAt (fun s : ℝ => (s : ℂ) + y * Complex.I) 1 x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * Complex.I)
  have hy : HasDerivAt (fun s : ℝ => (x : ℂ) + s * Complex.I) Complex.I y := by
    simpa using (((hasDerivAt_id y).ofReal_comp).mul_const Complex.I).const_add (x : ℂ)
  refine ⟨(hx.pow k).congr_deriv (by ring), (hy.pow k).congr_deriv (by ring), ?_⟩
  linear_combination ((k : ℂ) * ((x : ℂ) + y * Complex.I) ^ (k - 1)) * Complex.I_sq

/-- **The zero of a chiral power has finite order** (`#zero`).

For `k ≥ 1`, `(x + i y)^k` vanishes at the origin (this uses `k ≥ 1`), and its modulus is
`(√(x² + y²))^k = |(x, y)|^k`. So it vanishes to order exactly `k` at the origin and is not
identically zero: a single zero, even of high order, does not force vanishing. -/
theorem chiral_power_order {k : ℕ} (hk : 1 ≤ k) :
    (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) ^ k = 0 ∧
      ∀ x y : ℝ, ‖((x : ℂ) + y * Complex.I) ^ k‖ = Real.sqrt (x ^ 2 + y ^ 2) ^ k := by
  refine ⟨by simp [zero_pow (Nat.one_le_iff_ne_zero.mp hk)], fun x y => ?_⟩
  rw [norm_pow, Complex.norm_add_mul_I]

/-- The page's function `v(x, y) = max(x, 0)²`, written as a function of `x` alone, since it
does not depend on `y`. It is zero on the closed left half-plane `x ≤ 0` and equals `x²` for
`x > 0`. -/
def bump (x : ℝ) : ℝ :=
  max x 0 ^ 2

/-- **`v = max(x, 0)²` is differentiable with derivative `2 max(x, 0)`** (`#unbounded`).

For `x < 0` the function is `0` near `x`; for `x > 0` it is `x²` near `x`; at `x = 0` the
increment `v(h) ≤ h²` is `o(h)`, so the derivative there is `0 = 2 max(0, 0)`. -/
theorem hasDerivAt_bump (x : ℝ) : HasDerivAt bump (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : bump =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun s hs => by
        simp [bump, max_eq_right (Set.mem_Iio.1 hs).le]
    rw [max_eq_right hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [bump, zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, mul_zero, smul_zero]
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)).trans_isLittleO
      (Asymptotics.isLittleO_pow_id one_lt_two)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    rcases le_total h 0 with hh | hh
    · rw [max_eq_right hh]
      nlinarith [sq_nonneg h]
    · rw [max_eq_left hh]
  · have hev : bump =ᶠ[𝓝 x] fun s => s ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun s hs => by
        simp [bump, max_eq_left (Set.mem_Ioi.1 hs).le]
    rw [max_eq_left hx.le]
    exact ((hasDerivAt_pow 2 x).congr_deriv (by ring)).congr_of_eventuallyEq hev

/-- **`v = max(x, 0)²` is `C¹`** (`#unbounded`): it is differentiable everywhere
(`hasDerivAt_bump`) and its derivative `2 max(x, 0)` is continuous. -/
theorem contDiff_bump : ContDiff ℝ 1 bump := by
  have hd : deriv bump = fun x => 2 * max x 0 := funext fun x => (hasDerivAt_bump x).deriv
  refine contDiff_one_iff_deriv.2 ⟨fun x => (hasDerivAt_bump x).differentiableAt, ?_⟩
  rw [hd]
  fun_prop

/-- **The chiral derivative of `v`** (`#unbounded`).

Viewed as a complex-valued function on the plane, `v(x, y) = max(x, 0)²` has partial derivative
`2 max(x, 0)` in `x` and `0` in `y` (it does not depend on `y`). Hence
`(∂_x + i ∂_y) v = 2 max(x, 0)`. -/
theorem chiral_bump (x y : ℝ) :
    HasDerivAt (fun s : ℝ => ((bump s : ℝ) : ℂ)) ((2 * max x 0 : ℝ) : ℂ) x ∧
      HasDerivAt (fun _ : ℝ => ((bump x : ℝ) : ℂ)) 0 y :=
  ⟨(hasDerivAt_bump x).ofReal_comp, hasDerivAt_const y _⟩

/-- **`v` vanishes on a half-plane but not identically** (`#unbounded`): `v(x) = 0` for every
`x ≤ 0`, and `v(1) = 1`. -/
theorem bump_vanishes_not_zero : (∀ x : ℝ, x ≤ 0 → bump x = 0) ∧ bump 1 = 1 :=
  ⟨fun x hx => by simp [bump, max_eq_right hx], by simp [bump]⟩

/-- **The ratio is `2/x`** (`#unbounded`): for `x > 0`,
`|(∂_x + i ∂_y) v| / |v| = 2x / x² = 2/x`. The hypothesis `x > 0` makes the quotient
meaningful. At `x = 0` Lean sets both `0/0` and `2/0` to `0`, so the formal equality still
holds there. It fails for `x < 0`: at `x = -1` the left side is `0/0 = 0` and the right side
is `-2`. -/
theorem bump_ratio {x : ℝ} (hx : 0 < x) : |2 * max x 0| / |bump x| = 2 / x := by
  rw [bump, max_eq_left hx.le, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  field_simp

/-- **Points of a circle about `(-1, 0)` lie left of `x = t - 1`** (`#unbounded`).

If `(x + 1)² + y² = t²` with radius `t > 0`, then `(x + 1)² ≤ t²`, hence `x + 1 ≤ t`. The sign
`t > 0` is used: for `t = -2` the point `(1, 0)` satisfies the equation but `1 > t - 1`. -/
theorem circle_le {t x y : ℝ} (ht : 0 < t) (h : (x + 1) ^ 2 + y ^ 2 = t ^ 2) :
    x ≤ t - 1 := by
  have hsq : (x + 1) ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg y]
  have := abs_le_of_sq_le_sq hsq ht.le
  linarith [le_abs_self (x + 1)]

/-- **Small circles see no mass** (`#unbounded`): on the circle of radius `0 ≤ t ≤ 1` about
`(-1, 0)` every point has `x ≤ 0`, so `v = 0` on it. The hypothesis `0 ≤ t` is needed: for
`t = -2` the point `(1, 0)` lies on the set `(x + 1)² + y² = t²`. -/
theorem circle_nonpos {t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : (x + 1) ^ 2 + y ^ 2 = t ^ 2) : x ≤ 0 := by
  have hsq : (x + 1) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg y]
  have := abs_le_of_sq_le_sq hsq zero_le_one
  linarith [le_abs_self (x + 1)]

/-- **The pointwise lower bound on a circle** (`#unbounded`).

On the circle `(x + 1)² + y² = t²` with `t > 1`: `(2/(t-1)) |v| ≤ |(∂_x + i ∂_y) v|`. Where
`x ≤ 0` both sides involve `v = 0`. Where `x > 0`, `x ≤ t - 1` (`circle_le`) gives
`(2/(t-1)) x² ≤ (2/x) x² = 2x`. -/
theorem circle_bound {t x y : ℝ} (ht : 1 < t) (h : (x + 1) ^ 2 + y ^ 2 = t ^ 2) :
    2 / (t - 1) * |bump x| ≤ |2 * max x 0| := by
  rcases le_or_gt x 0 with hx | hx
  · simp [bump, max_eq_right hx]
  · have hxt := circle_le (by linarith) h
    rw [bump, max_eq_left hx.le, abs_of_pos (by positivity), abs_of_pos (by positivity),
      div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hxt (by linarith : (0 : ℝ) ≤ 2 * x)]

/-- **The ratio blows up as the circles shrink to radius one** (`#unbounded`):
`2/(t-1) → +∞` as `t → 1` from above. -/
theorem tendsto_circle_ratio : Tendsto (fun t : ℝ => 2 / (t - 1)) (𝓝[>] 1) atTop := by
  have hsub : Tendsto (fun t : ℝ => t - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht => ?_⟩
    · have : Tendsto (fun t : ℝ => t - 1) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_id.sub continuous_const).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact sub_pos.2 (Set.mem_Ioi.1 ht)
  refine ((tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop two_pos).congr fun t => ?_
  simp [div_eq_mul_inv]

/-- **The adjoint reduction** (`#examples`).

Let `S₊ = Sp`, `S₋ = Sm` be complex normed spaces, `D⁺ = Dp : S₊ → S₋` and
`D⁻ = Dm : S₋ → S₊` linear, and `V⁻ = V : S₋ → S₊` bounded linear. The graded operator is
`D₀ (u₊, u₋) = (D⁻ u₋, D⁺ u₊)`. If `D⁻ χ + V⁻ χ = 0`, then `u = (0, χ)` satisfies
`D₀ u = (-V⁻ χ, 0)` (linearity gives `D⁺ 0 = 0`) and `‖D₀ u‖ ≤ ‖V⁻‖ ‖u‖`. The norm on the
product is the maximum norm, so both sides reduce to `‖V⁻ χ‖ ≤ ‖V⁻‖ ‖χ‖`. Only the value
`D⁻ χ` enters: at a point `x` of the manifold, read it as a given vector `d = (D⁻χ)(x)` with
`d + V⁻(x) χ(x) = 0`; no differential operator is treated as a map on fiber values. -/
theorem adjoint_bound {Sp Sm : Type*} [NormedAddCommGroup Sp] [NormedSpace ℂ Sp]
    [NormedAddCommGroup Sm] [NormedSpace ℂ Sm] (Dp : Sp →ₗ[ℂ] Sm) (Dm : Sm →ₗ[ℂ] Sp)
    (V : Sm →L[ℂ] Sp) {χ : Sm} (hχ : Dm χ + V χ = 0) :
    ((Dm ((0 : Sp), χ).2, Dp ((0 : Sp), χ).1) : Sp × Sm) = (-V χ, 0) ∧
      ‖((Dm ((0 : Sp), χ).2, Dp ((0 : Sp), χ).1) : Sp × Sm)‖ ≤
        ‖V‖ * ‖(((0 : Sp), χ) : Sp × Sm)‖ := by
  have h1 : Dm χ = -V χ := eq_neg_of_add_eq_zero_left hχ
  refine ⟨by simp [h1], ?_⟩
  simp only [map_zero, h1, Prod.norm_def, norm_neg, norm_zero]
  rw [max_eq_left (norm_nonneg _), max_eq_right (norm_nonneg _)]
  exact V.le_opNorm χ

/-- **The logarithmic derivative of the mass** (`#argument`).

Let `H` be the mass, with `H(t) > 0`, and suppose `H′(t) = 2 λ(t) H(t) + 2 p(t)` with
`|p(t)| ≤ M H(t)` (on the page `p = (f, v)` and `|(f, v)| ≤ M H`). Then `log H` is
differentiable at `t` with derivative `H′/H`, and `H′/H ≤ 2 λ(t) + 2 M`, because
`2 p / H ≤ 2 |p| / H ≤ 2 M`. Positivity of `H(t)` is used for the logarithm and the division. -/
theorem hasDerivAt_log_mass {H lam p : ℝ → ℝ} {M t : ℝ} (hpos : 0 < H t)
    (hH : HasDerivAt H (2 * lam t * H t + 2 * p t) t) (hp : |p t| ≤ M * H t) :
    HasDerivAt (fun s => Real.log (H s)) ((2 * lam t * H t + 2 * p t) / H t) t ∧
      (2 * lam t * H t + 2 * p t) / H t ≤ 2 * lam t + 2 * M := by
  refine ⟨hH.log hpos.ne', ?_⟩
  rw [div_le_iff₀ hpos]
  nlinarith [le_abs_self (p t)]

/-- **A later positive mass bounds earlier masses below** (`#argument`).

Suppose on `[t₀, b]` the mass `H` is positive, `H′ = 2 λ H + 2 p` with `|p| ≤ M H`, and
`λ ≤ L`. Then for every `t ∈ [t₀, b]`, `H(t) ≥ H(b) e^{-2(L+M)(b-t)}`. Proof: by
`hasDerivAt_log_mass`, `log H(s) - 2(L+M) s` has derivative `≤ 2λ + 2M - 2(L+M) ≤ 0` on
`[t, b]`, so it is antitone there; compare its values at `t` and `b` and exponentiate. -/
theorem mass_lower_bound {H lam p : ℝ → ℝ} {t₀ b L M : ℝ}
    (hpos : ∀ t ∈ Icc t₀ b, 0 < H t)
    (hH : ∀ t ∈ Icc t₀ b, HasDerivAt H (2 * lam t * H t + 2 * p t) t)
    (hp : ∀ t ∈ Icc t₀ b, |p t| ≤ M * H t) (hlam : ∀ t ∈ Icc t₀ b, lam t ≤ L) :
    ∀ t ∈ Icc t₀ b, H b * Real.exp (-2 * (L + M) * (b - t)) ≤ H t := by
  intro t ht
  have hsub : Icc t b ⊆ Icc t₀ b := Icc_subset_Icc ht.1 le_rfl
  have hb : b ∈ Icc t₀ b := ⟨ht.1.trans ht.2, le_rfl⟩
  have hφ : ∀ s ∈ Icc t b, HasDerivAt (fun s => Real.log (H s) - s * (2 * (L + M)))
      ((2 * lam s * H s + 2 * p s) / H s - 2 * (L + M)) s := fun s hs =>
    (hasDerivAt_log_mass (hpos s (hsub hs)) (hH s (hsub hs)) (hp s (hsub hs))).1.sub
      (hasDerivAt_mul_const _)
  have hanti : AntitoneOn (fun s => Real.log (H s) - s * (2 * (L + M))) (Icc t b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t b)
      (fun s hs => (hφ s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hφ s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    have hs' := interior_subset hs
    rw [(hφ s hs').deriv]
    have := (hasDerivAt_log_mass (hpos s (hsub hs')) (hH s (hsub hs')) (hp s (hsub hs'))).2
    linarith [hlam s (hsub hs')]
  have hcmp := hanti ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
  simp only at hcmp
  rw [← Real.exp_log (hpos b hb), ← Real.exp_add]
  calc Real.exp (Real.log (H b) + -2 * (L + M) * (b - t))
      ≤ Real.exp (Real.log (H t)) := Real.exp_le_exp.2 (by linarith)
    _ = H t := Real.exp_log (hpos t ht)

/-- **The derivative of the exponential map at the zero section** (`#radius`).

In a trivialization `E × E` of the tangent bundle near `x`, the derivative of
`(p, ξ) ↦ (p, exp_p ξ)` at `(x, 0)` is `(h, v) ↦ (h, h + v)`. This linear map is a continuous
linear equivalence with inverse `(h, w) ↦ (h, w - h)`; this is the hypothesis of the inverse
function theorem used on the page (the inverse function theorem itself is not applied here). -/
theorem expDeriv_equiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ e : (E × E) ≃L[ℝ] (E × E), (∀ h v : E, e (h, v) = (h, h + v)) ∧
      ∀ h w : E, e.symm (h, w) = (h, w - h) := by
  let f : (E × E) →L[ℝ] (E × E) :=
    (ContinuousLinearMap.fst ℝ E E).prod
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)
  let g : (E × E) →L[ℝ] (E × E) :=
    (ContinuousLinearMap.fst ℝ E E).prod
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E)
  refine ⟨ContinuousLinearEquiv.equivOfInverse f g (fun q => ?_) (fun q => ?_),
    fun h v => ?_, fun h w => ?_⟩
  · simp [f, g]
  · simp [f, g]
  · simp [f]
  · simp [g]

/-- **The clopen step** (`#connected`). In a connected (indeed preconnected) space, a nonempty
open set `Z` with `closure Z ⊆ Z` is the whole space: it is closed and open. On the page `Z` is
the set of points near which `u = 0` almost everywhere. -/
theorem eq_univ_of_closure_subset {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {Z : Set X} (hopen : IsOpen Z) (hne : Z.Nonempty) (hcl : closure Z ⊆ Z) :
    Z = Set.univ :=
  IsClopen.eq_univ ⟨closure_subset_iff_isClosed.1 hcl, hopen⟩ hne

/-- **A nearby center** (`#connected`). If `dist p x < r/2` then the ball of radius `r/2` about
`x` lies in the ball of radius `r` about `p`, by the triangle inequality. On the page this is how
a zero ball `B_r(p)` with `p ∈ Z` close to `x` contains a neighborhood of `x`. -/
theorem ball_subset_of_dist_lt {X : Type*} [PseudoMetricSpace X] {p x : X} {r : ℝ}
    (h : dist p x < r / 2) : Metric.ball x (r / 2) ⊆ Metric.ball p r := by
  intro y hy
  rw [Metric.mem_ball] at hy ⊢
  linarith [dist_triangle y x p, dist_comm p x]

end RicciFlow.Gauge.UniqueContinuationExamples
