/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Weighted length of a moving interval, and the steps of the transport formula

Source: *Weighted area in a moving metric*, Geometric Measure Theory, Chapter 13, §1
(`geometric-measure-theory/weighted-motion.html`, sections `#interval`, `#compute`,
`#measure`, `#motion`). This file checks the explicit one-dimensional model and four
finite-dimensional steps of the page's transport formula. The transport formula itself
(an integral over a moving immersed submanifold of a manifold with a moving metric) is
**not proved here**.

## The interval model (`#interval`, `#compute`)

Let `x(s, t)` be the position at time `t` of the point with label `s ∈ [0, 1]`, and let
`x_s` be its derivative in `s`. With the weight `u(x) = x` the weighted length is
`I(t) = ∫₀¹ x x_s ds`. The page differentiates under the integral sign and integrates
`x_t x_s + x x_st = ∂_s(x x_t)`. Here we use another route: for each fixed `t` the
fundamental theorem of calculus gives `I(t) = x(1,t)²/2 − x(0,t)²/2`, because
`x x_s = ∂_s(x²/2)`. Differentiating the endpoint values in `t` gives the page's formula
`I′(t) = [x x_t]₀¹` (`hasDerivAt_weightedLength`). This route needs only the `s`-derivative
for times near `t`, integrability of `x x_s`, and the `t`-derivatives at the two ends; it does
not need mixed partial derivatives, and it does not need `x_s > 0` (that sign is what makes
`x_s ds` a length element, not what makes the identity true).

For the page's two motions:
* fixed ends, `x = s + t s (1 − s)`: `∫₀¹ x_t x_s = 1/6` and `∫₀¹ x x_st = −1/6` for every
  `t`, and `x_s ≥ 1 − t > 0` for `0 ≤ t < 1`; the weighted length has derivative `0`;
* moving right end, `x = (1 + t) s`: `x_t x_s` and `x x_st` both equal `s (1 + t)`, with
  integral `(1 + t)/2`, and `I′(t) = 1 + t = x(1,t) · x_t(1,t)`.

## Steps of the transport formula (`#measure`, `#motion`)

* Jacobi's formula at the identity: `d/dt det(1 + tM)|₀ = tr M`, and therefore
  `d/dt √det(1 + tM)|₀ = tr M / 2`. This is the factor `1/2` in
  `∂_t √det G / √det G = ½ Σ Ġ_ii` at `G = 1`, for the path `G(t) = 1 + tM` (a general `C¹`
  path of matrices with `G(0) = 1` is not treated here).
* Symmetry of the Christoffel symbols swaps the two slots of the contraction:
  `Σ_{β,γ} Γ^α_{βγ} V^β e^γ = Σ_{β,γ} Γ^α_{βγ} e^β V^γ`. Together with the commutation of
  the mixed partials `∂_t∂_iF = ∂_i∂_tF` (an input here, not proved) this is
  `∇_t e_i = ∇_{e_i} V`.
* Differentiating an orthogonality relation: if `⟨a(r), b(r)⟩ = 0` near `s`, then
  `⟨a′(s), b(s)⟩ = −⟨a(s), b′(s)⟩`. This is the step
  `⟨∇_{e_i} V^⊥, e_i⟩ = −⟨V^⊥, ∇_{e_i} e_i⟩`, written for curves in a fixed inner product
  space (the covariant version is not proved here).
* The sign check: with `tr_P ġ = 0`, `div V^⊤ = 0` and `V = H`, the density rate
  `½ tr_P ġ + div V^⊤ − ⟨H, V⟩` equals `−|H|²` (pure algebra).
-/

namespace RicciFlow.MeasureTheory.WeightedTransportInterval

/-! ### The interval model -/

/-- The pointwise identity behind the page's computation: if `x` has `s`-derivative `x_s`
and the velocity `x_t` has `s`-derivative `x_st` at `s`, then the product `x x_t` has
`s`-derivative `x_t x_s + x x_st`. This is the product rule (`HasDerivAt.mul`). -/
theorem hasDerivAt_position_mul_velocity (x xt : ℝ → ℝ) (s xs xst : ℝ)
    (hx : HasDerivAt x xs s) (hxt : HasDerivAt xt xst s) :
    HasDerivAt (fun r => x r * xt r) (xt s * xs + x s * xst) s := by
  convert hx.fun_mul hxt using 1
  ring

/-- The weighted length at one time. If `x` has derivative `xs s` at every `s ∈ [0, 1]`
and `x · xs` is integrable on `[0, 1]`, then `∫₀¹ x xs ds = x(1)²/2 − x(0)²/2`, by the
fundamental theorem of calculus applied to `x²/2`. -/
theorem weightedLength_eq_endpoint (x xs : ℝ → ℝ)
    (hx : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt x (xs s) s)
    (hint : IntervalIntegrable (fun s => x s * xs s) MeasureTheory.volume 0 1) :
    (∫ s in (0 : ℝ)..1, x s * xs s) = x 1 ^ 2 / 2 - x 0 ^ 2 / 2 := by
  have h : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun r => x r * x r / 2) (x s * xs s) s := by
    intro s hs
    convert ((hx s hs).fun_mul (hx s hs)).div_const 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hint]
  ring

/-- **The interval transport formula** `I′(τ) = [x x_t]₀¹`.

Here `x s t` is the position of label `s` at time `t` and `xs s t` its `s`-derivative,
assumed for all `s ∈ [0, 1]` and all `t` near `τ` (hypothesis `hx`), with `x · xs`
integrable on `[0, 1]` for `t` near `τ` (hypothesis `hint`). The ends move with velocities
`a₀ = ∂_t x(0, τ)` and `a₁ = ∂_t x(1, τ)`. Then the weighted length
`I(t) = ∫₀¹ x xs ds` has derivative `x(1, τ) a₁ − x(0, τ) a₀` at `τ`: the left end enters
with a minus sign (outward direction `−1`), the right end with a plus sign.

Proof: `hx` and `hint` give `I(t) = x(1,t)²/2 − x(0,t)²/2` near `τ`
(`weightedLength_eq_endpoint`); differentiate the right side. -/
theorem hasDerivAt_weightedLength (x xs : ℝ → ℝ → ℝ) (τ a₀ a₁ : ℝ)
    (hx : ∀ᶠ t in nhds τ, ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun r => x r t) (xs s t) s)
    (hint : ∀ᶠ t in nhds τ,
      IntervalIntegrable (fun s => x s t * xs s t) MeasureTheory.volume 0 1)
    (h₀ : HasDerivAt (fun t => x 0 t) a₀ τ) (h₁ : HasDerivAt (fun t => x 1 t) a₁ τ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..1, x s t * xs s t) (x 1 τ * a₁ - x 0 τ * a₀) τ := by
  have hI : (fun t => ∫ s in (0 : ℝ)..1, x s t * xs s t) =ᶠ[nhds τ]
      fun t => x 1 t * x 1 t / 2 - x 0 t * x 0 t / 2 := by
    filter_upwards [hx, hint] with t ht hit
    rw [weightedLength_eq_endpoint (fun r => x r t) (fun r => xs r t) ht hit]
    ring
  have hd : HasDerivAt (fun t => x 1 t * x 1 t / 2 - x 0 t * x 0 t / 2)
      (x 1 τ * a₁ - x 0 τ * a₀) τ := by
    convert ((h₁.fun_mul h₁).div_const 2).fun_sub ((h₀.fun_mul h₀).div_const 2) using 1
    ring
  exact hd.congr_of_eventuallyEq hI

/-- First motion, fixed ends: `x = s + t s (1 − s)`, so `x_t = s (1 − s)` and
`x_s = 1 + t (1 − 2s)`. For every `t`, `∫₀¹ x_t x_s ds = 1/6` (the green "Motion" bar);
the `t`-term integrates to zero. -/
theorem fixedEnds_motion_integral (t : ℝ) :
    (∫ s in (0 : ℝ)..1, (s - s ^ 2) * (1 + t * (1 - 2 * s))) = 1 / 6 := by
  have h : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => s ^ 2 / 2 - s ^ 3 / 3 + t * (s ^ 2 / 2 - s ^ 3 + s ^ 4 / 2))
      ((s - s ^ 2) * (1 + t * (1 - 2 * s))) s := by
    intro s _
    have hq := (((hasDerivAt_pow 2 s).div_const 2).fun_sub (hasDerivAt_pow 3 s)).fun_add
      ((hasDerivAt_pow 4 s).div_const 2)
    convert (((hasDerivAt_pow 2 s).div_const 2).fun_sub
      ((hasDerivAt_pow 3 s).div_const 3)).fun_add (hq.const_mul t) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- First motion, fixed ends: `x = s + t s (1 − s)` and `x_st = 1 − 2s`. For every `t`,
`∫₀¹ x x_st ds = −1/6` (the copper "Stretch" bar). With the previous integral the sum is
`0`, which is the endpoint term `[x x_t]₀¹ = 0` since `x_t = 0` at both ends. -/
theorem fixedEnds_stretch_integral (t : ℝ) :
    (∫ s in (0 : ℝ)..1, (s + t * s * (1 - s)) * (1 - 2 * s)) = -(1 / 6) := by
  have h : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => s ^ 2 / 2 - 2 * s ^ 3 / 3 + t * (s ^ 2 / 2 - s ^ 3 + s ^ 4 / 2))
      ((s + t * s * (1 - s)) * (1 - 2 * s)) s := by
    intro s _
    have hq := (((hasDerivAt_pow 2 s).div_const 2).fun_sub (hasDerivAt_pow 3 s)).fun_add
      ((hasDerivAt_pow 4 s).div_const 2)
    convert (((hasDerivAt_pow 2 s).div_const 2).fun_sub
      (((hasDerivAt_pow 3 s).const_mul 2).div_const 3)).fun_add (hq.const_mul t) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- First motion: the slope `x_s = 1 + t (1 − 2s)` satisfies `x_s ≥ 1 − t > 0` for
`0 ≤ t < 1` and `s ∈ [0, 1]`, so `x_s ds` is a length element on the page's time range
`0 ≤ t ≤ 0.9`. (The difference is `x_s − (1 − t) = 2t(1 − s) ≥ 0`.) -/
theorem fixedEnds_slope_pos (t s : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 - t ≤ 1 + t * (1 - 2 * s) ∧ 0 < 1 - t := by
  refine ⟨?_, by linarith⟩
  nlinarith [mul_nonneg ht0 (sub_nonneg.2 hs.2)]

/-- First motion: the weighted length `I(t) = ∫₀¹ x x_s ds` of `x = s + t s (1 − s)` has
derivative `0` at every time, as `hasDerivAt_weightedLength` predicts: both ends are fixed
(`x(0, t) = 0`, `x(1, t) = 1`). -/
theorem fixedEnds_hasDerivAt (τ : ℝ) :
    HasDerivAt
      (fun t : ℝ => ∫ s in (0 : ℝ)..1, (s + t * s * (1 - s)) * (1 + t * (1 - 2 * s))) 0 τ := by
  have hx : ∀ᶠ t in nhds τ, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => r + t * r * (1 - r)) (1 + t * (1 - 2 * s)) s :=
    Filter.Eventually.of_forall fun t s _ => by
      convert (hasDerivAt_id' s).fun_add (((hasDerivAt_id' s).const_mul t).fun_mul
        ((hasDerivAt_const (x := s) (c := (1 : ℝ))).fun_sub (hasDerivAt_id' s))) using 1
      ring
  have hint : ∀ᶠ t in nhds τ, IntervalIntegrable
      (fun s : ℝ => (s + t * s * (1 - s)) * (1 + t * (1 - 2 * s))) MeasureTheory.volume 0 1 :=
    Filter.Eventually.of_forall fun _ => Continuous.intervalIntegrable (by fun_prop) _ _
  have h₀ : HasDerivAt (fun t : ℝ => (0 : ℝ) + t * 0 * (1 - 0)) 0 τ := by
    simpa using hasDerivAt_const (x := τ) (c := (0 : ℝ))
  have h₁ : HasDerivAt (fun t : ℝ => (1 : ℝ) + t * 1 * (1 - 1)) 0 τ := by
    simpa using hasDerivAt_const (x := τ) (c := (1 : ℝ))
  exact (hasDerivAt_weightedLength (fun s t => s + t * s * (1 - s))
    (fun s t => 1 + t * (1 - 2 * s)) τ 0 0 hx hint h₀ h₁).congr_deriv (by simp)

/-- Second motion, moving right end: for `x = (1 + t) s` both `x_t x_s` and `x x_st` equal
`s (1 + t)`, and `∫₀¹ s (1 + t) ds = (1 + t)/2`. -/
theorem movingEnd_integral (t : ℝ) : (∫ s in (0 : ℝ)..1, s * (1 + t)) = (1 + t) / 2 := by
  rw [intervalIntegral.integral_mul_const, integral_id]
  ring

/-- Second motion: the weighted length `I(t) = ∫₀¹ x x_s ds` of `x = (1 + t) s`, with
`x_s = 1 + t`, has derivative `1 + τ` at `τ`. This is the endpoint term
`x(1, τ) · x_t(1, τ) = (1 + τ) · 1`; the left end `x(0, t) = 0` contributes nothing. -/
theorem movingEnd_hasDerivAt (τ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..1, (1 + t) * s * (1 + t)) (1 + τ) τ := by
  have hx : ∀ᶠ t in nhds τ, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => (1 + t) * r) (1 + t) s :=
    Filter.Eventually.of_forall fun t s _ =>
      ((hasDerivAt_id' s).const_mul (1 + t)).congr_deriv (mul_one _)
  have hint : ∀ᶠ t in nhds τ, IntervalIntegrable
      (fun s : ℝ => (1 + t) * s * (1 + t)) MeasureTheory.volume 0 1 :=
    Filter.Eventually.of_forall fun _ => Continuous.intervalIntegrable (by fun_prop) _ _
  have h₀ : HasDerivAt (fun t : ℝ => (1 + t) * 0) 0 τ := by
    simpa using hasDerivAt_const (x := τ) (c := (0 : ℝ))
  have h₁ : HasDerivAt (fun t : ℝ => (1 + t) * 1) 1 τ := by
    simpa using (hasDerivAt_id' τ).const_add 1
  exact (hasDerivAt_weightedLength (fun s t => (1 + t) * s) (fun _ t => 1 + t) τ 0 1
    hx hint h₀ h₁).congr_deriv (by simp)

/-! ### Jacobi's formula at the identity (`#measure`) -/

/-- **Jacobi's formula at the identity.** For a square real matrix `M`,
`t ↦ det(1 + t M)` has derivative `tr M` at `t = 0`.

Proof: `det(1 + t M)` is the value at `t` of the polynomial `det(1 + X • M)`, whose
derivative at `0` is `tr M` (Mathlib's `Matrix.derivative_det_one_add_X_smul`). -/
theorem hasDerivAt_det_one_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : HasDerivAt (fun t : ℝ => (1 + t • M).det) M.trace 0 := by
  have hp : ∀ t : ℝ,
      (1 + t • M).det = ((1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det).eval t := by
    intro t
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, map_add, map_one]
    congr 2
    ext i j
    simp [mul_comm t]
  have h := Polynomial.hasDerivAt
    ((1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det) (0 : ℝ)
  rw [Matrix.derivative_det_one_add_X_smul] at h
  rw [funext hp]
  exact h

/-- **The factor `1/2` of the volume element.** For a square real matrix `M`,
`t ↦ √det(1 + t M)` has derivative `tr M / 2` at `t = 0`: at `det = 1` the square root
halves the rate of the determinant. With `M = Ġ` this is `∂_t √det G = ½ Σ Ġ_ii` at
`G = 1` for the path `G(t) = 1 + t Ġ`. -/
theorem hasDerivAt_sqrt_det_one_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 + t • M).det) (M.trace / 2) 0 :=
  ((hasDerivAt_det_one_add_smul M).sqrt (by simp)).congr_deriv (by simp)

/-! ### Symmetric Christoffel symbols (`#motion`) -/

/-- **Swapping the slots of a symmetric contraction.** If `Γ α β γ = Γ α γ β` for all
indices (torsion-free connection), then for vectors `V, e` and each `α`,
`Σ_{β,γ} Γ^α_{βγ} V^β e^γ = Σ_{β,γ} Γ^α_{βγ} e^β V^γ`. -/
theorem christoffel_contraction_symm {ι : Type*} [Fintype ι] (Γ : ι → ι → ι → ℝ)
    (hΓ : ∀ α β γ, Γ α β γ = Γ α γ β) (V e : ι → ℝ) (α : ι) :
    (∑ β, ∑ γ, Γ α β γ * V β * e γ) = ∑ β, ∑ γ, Γ α β γ * e β * V γ := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [hΓ α γ β]
  ring

/-- **`∇_t e_i = ∇_{e_i} V` in coordinates.** In coordinates
`(∇_t e_i)^α = ∂_t∂_iF^α + Σ Γ^α_{βγ} V^β e_i^γ` and
`(∇_{e_i} V)^α = ∂_i∂_tF^α + Σ Γ^α_{βγ} e_i^β V^γ`. Given one vector `D` standing for both
mixed second derivatives (their equality, `∂_t∂_iF = ∂_i∂_tF`, is an input here, not proved),
the two rows agree for symmetric `Γ`. -/
theorem covariant_rows_eq {ι : Type*} [Fintype ι] (Γ : ι → ι → ι → ℝ)
    (hΓ : ∀ α β γ, Γ α β γ = Γ α γ β) (V e D : ι → ℝ) (α : ι) :
    D α + (∑ β, ∑ γ, Γ α β γ * V β * e γ) = D α + ∑ β, ∑ γ, Γ α β γ * e β * V γ := by
  rw [christoffel_contraction_symm Γ hΓ]

/-! ### Differentiating an orthogonality relation and the sign check (`#motion`) -/

/-- **Derivative of an orthogonality relation.** For curves `a, b` in a real inner product
space with derivatives `a′, b′` at `s`, if `⟨a(r), b(r)⟩ = 0` for all `r` near `s`, then
`⟨a′, b(s)⟩ = −⟨a(s), b′⟩`. (Product rule: the derivative of the vanishing function
`⟨a, b⟩` is `⟨a(s), b′⟩ + ⟨a′, b(s)⟩ = 0`.) -/
theorem inner_hasDerivAt_eq_neg_of_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : ℝ → E) (s : ℝ) (a' b' : E) (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) (horth : ∀ᶠ r in nhds s, inner ℝ (a r) (b r) = 0) :
    inner ℝ a' (b s) = -inner ℝ (a s) b' := by
  have h1 := HasDerivAt.inner ℝ ha hb
  have h2 : HasDerivAt (fun r => inner ℝ (a r) (b r)) 0 s :=
    (hasDerivAt_const (x := s) (c := (0 : ℝ))).congr_of_eventuallyEq horth
  have := h1.unique h2
  linarith

/-- **The sign check.** With a fixed metric (`tr_P ġ = 0`), no tangential divergence
(`div V^⊤ = 0`) and normal velocity `V = H`, the density rate
`½ tr_P ġ + div V^⊤ − ⟨H, V⟩` equals `−|H|²`: the area element decreases under mean
curvature flow. This is algebra only. -/
theorem meanCurvature_density_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (trg divT : ℝ) (H V : E) (htr : trg = 0) (hdiv : divT = 0) (hV : V = H) :
    (1 / 2) * trg + divT - inner ℝ H V = -‖H‖ ^ 2 := by
  rw [htr, hdiv, hV, real_inner_self_eq_norm_sq]
  ring

end RicciFlow.MeasureTheory.WeightedTransportInterval
