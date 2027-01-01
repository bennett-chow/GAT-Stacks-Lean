/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Comparison.JacobiIVP
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # In nonpositive curvature the length of a Jacobi field is convex

Source: Differential Geometry Stacks Project (ricciflow.org), page
`threetheorems/riemannian-geometry/foundations/cartan-hadamard/`, the step "no conjugate points
in nonpositive curvature".

Setting. A parallel orthonormal frame along a geodesic identifies every tangent space with one
real inner product space `E`. A Jacobi field becomes a `C²` map `J : ℝ → E` with
`J''(t) = -C(t) J(t)`, where `C(t) v = Rm(v, γ') γ'` read in the frame. Nonpositive sectional
curvature means `⟨C(t) u, u⟩ ≤ 0` for every `u` (the tangent direction contributes `0`).

Main results, under `⟨C(t) u, u⟩ ≤ 0` for all `t` and `u`:

* `convexOn_norm`: `t ↦ ‖J(t)‖` is convex on all of `ℝ`, including across zeros of `J`.
* `convexOn_norm_sq`: `t ↦ ‖J(t)‖²` is convex on `ℝ`.

The computation. Write `q = ‖J‖²` and `p = ⟨J, J'⟩`, so `q' = 2p` and
`p' = ‖J'‖² + ⟨J, J''⟩ = ‖J'‖² - ⟨C J, J⟩ ≥ ‖J'‖²`. Where `J ≠ 0`, `‖J‖ = √q` has
`‖J‖ ‖J‖'' = ‖J'‖² - ⟨J, J'⟩² / ‖J‖² - ⟨C J, J⟩ ≥ 0` by Cauchy–Schwarz. At a zero of `J` the
function `‖J‖` need not be differentiable (for `C = 0`, `J(t) = t w` gives `|t| ‖w‖`), so we
smooth it: for `δ > 0` put `f_δ = √(q + δ)`. Then `f_δ' = p / f_δ` and
`f_δ'' = (p' f_δ² - p²) / f_δ³`, and `p' f_δ² ≥ ‖J'‖² ‖J‖² ≥ ⟨J, J'⟩² = p²`
(`convexOn_sqrt_norm_sq_add`). Since `‖J‖ ≤ f_{ε²} ≤ ‖J‖ + ε`, the convexity inequality for
`f_{ε²}` gives the one for `‖J‖` up to an error `ε`, for every `ε > 0`.

The sign hypothesis cannot be dropped. Along a unit-speed great circle `γ` on the unit round
sphere, `C(t) v = v - ⟨v, γ'(t)⟩ γ'(t)`; so `C(t) γ'(t) = 0`, and `C(t)` is the identity on the
normal space. For a nonzero parallel normal field `w`, the Jacobi field `J(t) = sin t · w(t)` has
`‖J(t)‖ = |sin t| ‖w‖`, which is not convex (it vanishes at `0` and `π` but not between).
-/

open Set

namespace RicciFlow.Geometry.Comparison.JacobiConvex

open RicciFlow.Geometry.Comparison.JacobiIVP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Derivatives of a Jacobi field.** For `J ∈ jacobiSolutions C`, the map `J` has derivative
`J'(t) = deriv J t` at every `t`, and `J'` has derivative `-C(t) J(t)`: this is the Jacobi
equation `J'' = -C J`, read off from `iteratedDeriv 2 J = -C J` and `J ∈ C²`. -/
theorem hasDerivAt_of_mem {C : ℝ → E →L[ℝ] E} {J : ℝ → E} (hJ : J ∈ jacobiSolutions C)
    (t : ℝ) : HasDerivAt J (deriv J t) t ∧ HasDerivAt (deriv J) (-(C t) (J t)) t := by
  obtain ⟨hJ2, hJR⟩ := hJ
  have hd : ContDiff ℝ 1 (deriv J) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hJ2
    exact hJ2.2.2
  have h2 : deriv (deriv J) t = -(C t) (J t) := by
    rw [← hJR t, iteratedDeriv_succ, iteratedDeriv_one]
  refine ⟨((hJ2.differentiable (by norm_num)) t).hasDerivAt, ?_⟩
  rw [← h2]
  exact ((hd.differentiable (by norm_num)) t).hasDerivAt

/-- **The smoothed length is convex.** Let `⟨C(t) u, u⟩ ≤ 0` for all `t, u` and let `J` solve
`J'' = -C J`. For every `δ > 0` the function `f(t) = √(‖J(t)‖² + δ)` is convex on `ℝ`.
With `p = ⟨J, J'⟩` one has `f' = p / f` and `f'' = (p' f² - p²) / f³`, where
`p' = ‖J'‖² - ⟨C J, J⟩ ≥ ‖J'‖²` uses the curvature sign, and `f² ≥ ‖J‖²` together with
Cauchy–Schwarz `p² ≤ ‖J‖² ‖J'‖²` gives `p' f² ≥ p²`. The constant `δ > 0` keeps `f > 0`,
so `f` is differentiable even where `J` vanishes. -/
theorem convexOn_sqrt_norm_sq_add {C : ℝ → E →L[ℝ] E} (hC : ∀ t u, inner ℝ (C t u) u ≤ 0)
    {J : ℝ → E} (hJ : J ∈ jacobiSolutions C) {δ : ℝ} (hδ : 0 < δ) :
    ConvexOn ℝ univ (fun t => √(‖J t‖ ^ 2 + δ)) := by
  set f : ℝ → ℝ := fun t => √(‖J t‖ ^ 2 + δ) with hf_def
  set p : ℝ → ℝ := fun t => inner ℝ (J t) (deriv J t) with hp_def
  have hfpos : ∀ t, 0 < f t := fun t => Real.sqrt_pos.2 (by positivity)
  have hfsq : ∀ t, f t ^ 2 = ‖J t‖ ^ 2 + δ := fun t => Real.sq_sqrt (by positivity)
  have hf : ∀ t, HasDerivAt f (p t / f t) t := by
    intro t
    have hq := ((hasDerivAt_of_mem hJ t).1.norm_sq).add_const δ
    refine (hq.sqrt (by positivity)).congr_deriv ?_
    simp only [hf_def, hp_def]
    field_simp
  have hp : ∀ t, HasDerivAt p
      (inner ℝ (J t) (-(C t) (J t)) + inner ℝ (deriv J t) (deriv J t)) t := fun t =>
    HasDerivAt.inner ℝ (hasDerivAt_of_mem hJ t).1 (hasDerivAt_of_mem hJ t).2
  have hg : ∀ t, HasDerivAt (fun s => p s / f s)
      (((inner ℝ (J t) (-(C t) (J t)) + inner ℝ (deriv J t) (deriv J t)) * f t
        - p t * (p t / f t)) / f t ^ 2) t := fun t =>
    (hp t).div (hf t) (hfpos t).ne'
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).hasDerivWithinAt) (fun t _ => (hg t).hasDerivWithinAt) ?_
  intro t _
  have hC' : 0 ≤ inner ℝ (J t) (-(C t) (J t)) := by
    rw [inner_neg_right, real_inner_comm]
    linarith [hC t (J t)]
  have hJ' : inner ℝ (deriv J t) (deriv J t) = ‖deriv J t‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hCS : p t ^ 2 ≤ ‖J t‖ ^ 2 * ‖deriv J t‖ ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (abs_le.1 (abs_real_inner_le_norm _ _)).1
      (abs_le.1 (abs_real_inner_le_norm _ _)).2
  have hft := hfpos t
  have hnum : 0 ≤ (inner ℝ (J t) (-(C t) (J t)) + inner ℝ (deriv J t) (deriv J t)) * f t ^ 2
      - p t ^ 2 := by
    rw [hfsq, hJ']
    nlinarith [sq_nonneg ‖J t‖, sq_nonneg ‖deriv J t‖]
  have : ((inner ℝ (J t) (-(C t) (J t)) + inner ℝ (deriv J t) (deriv J t)) * f t
        - p t * (p t / f t)) = ((inner ℝ (J t) (-(C t) (J t))
          + inner ℝ (deriv J t) (deriv J t)) * f t ^ 2 - p t ^ 2) / f t := by
    field_simp
  rw [this]
  positivity

/-- **Convexity of the length of a Jacobi field in nonpositive curvature.** Let `E` be a real
inner product space, `C : ℝ → (E →L[ℝ] E)` with `⟨C(t) u, u⟩ ≤ 0` for all `t` and `u`
(nonpositive sectional curvature, in the convention `C(t) v = Rm(v, γ') γ'`), and `J` a `C²`
solution of `J'' = -C J`. Then `t ↦ ‖J(t)‖` is convex on all of `ℝ`. No continuity of `C` is
needed. The sign hypothesis enters through `convexOn_sqrt_norm_sq_add`; letting the smoothing
`δ = ε²` tend to `0` uses `‖J‖ ≤ √(‖J‖² + ε²) ≤ ‖J‖ + ε`. -/
theorem convexOn_norm {C : ℝ → E →L[ℝ] E} (hC : ∀ (t : ℝ) (u : E), inner ℝ (C t u) u ≤ 0)
    {J : ℝ → E} (hJ : J ∈ jacobiSolutions C) : ConvexOn ℝ univ (fun t => ‖J t‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := (convexOn_sqrt_norm_sq_add hC hJ (pow_pos hε 2)).2 (mem_univ x)
    (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h
  have lo : ∀ z, ‖J z‖ ≤ √(‖J z‖ ^ 2 + ε ^ 2) := fun z =>
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
  have hi : ∀ z, √(‖J z‖ ^ 2 + ε ^ 2) ≤ ‖J z‖ + ε := fun z =>
    (Real.sqrt_le_left (by positivity)).2 (by nlinarith [norm_nonneg (J z)])
  have h1 := mul_le_mul_of_nonneg_left (hi x) ha
  have h2 := mul_le_mul_of_nonneg_left (hi y) hb
  have e : a * (‖J x‖ + ε) + b * (‖J y‖ + ε) = a * ‖J x‖ + b * ‖J y‖ + ε := by
    linear_combination ε * hab
  linarith [lo (a * x + b * y)]

/-- **Convexity of the squared length.** Under the hypotheses of `convexOn_norm`,
`t ↦ ‖J(t)‖²` is convex on `ℝ`: the square of a nonnegative convex function is convex.
(Directly, `(‖J‖²)'' = 2 ‖J'‖² - 2 ⟨C J, J⟩ ≥ 0`.) -/
theorem convexOn_norm_sq {C : ℝ → E →L[ℝ] E} (hC : ∀ (t : ℝ) (u : E), inner ℝ (C t u) u ≤ 0)
    {J : ℝ → E} (hJ : J ∈ jacobiSolutions C) : ConvexOn ℝ univ (fun t => ‖J t‖ ^ 2) :=
  (convexOn_norm hC hJ).pow (fun _ _ => norm_nonneg _) 2

end RicciFlow.Geometry.Comparison.JacobiConvex
