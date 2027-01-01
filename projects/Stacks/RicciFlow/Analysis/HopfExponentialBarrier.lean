/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Sqrt

/-! # The exponential barrier in the strong maximum principle

Source: Foundations, "An interior maximum for a weak subsolution",
`foundations/complete-distance/harmonic-comparison.html#smooth-maximum`
(also `#positive-part`).

Write `ξ = x - y ∈ ℝⁿ` for the position relative to the center `y` of a coordinate ball of
radius `r > 0`, and `|ξ|² = ∑ᵢ ξᵢ²`. The page uses the barrier
`V(ξ) = exp(-α|ξ|²) - exp(-αr²)` on the annulus `r/2 ≤ |ξ| ≤ r`, and an operator
`L = aⁱʲ∂ᵢⱼ + cⁱ∂ᵢ` with a uniformly positive definite matrix `a`.

What this file proves, all in coordinates on `Fin n → ℝ`:

* The first and second partial derivatives of `V`, as derivatives along coordinate lines
  `t ↦ ξ + t eᵢ`: `∂ᵢV = -2αξᵢ e^{-α|ξ|²}` and
  `∂ⱼ(∂ᵢV) = (4α²ξᵢξⱼ - 2αδᵢⱼ) e^{-α|ξ|²}` (`hasDerivAt_barrier_line`,
  `hasDerivAt_barrier_partial_line`).
* The operator identity `LV = e^{-α|ξ|²} (4α² aⁱʲξᵢξⱼ - 2α(tr a + cⁱξᵢ))`, where `LV`
  means the sum `aⁱʲ ∂ᵢⱼV + cⁱ ∂ᵢV` with the derivative values above inserted
  (`operator_barrier_eq`).
* The choice of `α`: if `aⁱʲξᵢξⱼ ≥ λ|ξ|²` with `λ > 0`, `|ξ| ≥ r/2`, `tr a ≤ Λ` with
  `Λ ≥ 0`, `|cⁱξᵢ| ≤ K` and `α > 2(Λ + K)/(λr²)`, then the bracket is positive, so `LV > 0`:
  with this sign convention `V` is a strict subsolution, `LV > 0` (`bracket_pos`,
  `operator_barrier_pos`).
* `V > 0` for `|ξ| < r` (when `α > 0`), `V = 0` for `|ξ| = r`, and the radial profile has
  derivative `-2αr e^{-αr²}` at `s = r` (`barrier_pos`, `barrier_eq_zero`,
  `hasDerivAt_barrier_radial`).
* The outward derivative bound along one ray: if `h(r) = 0` and `h ≤ -εV` on `[r/2, r]`,
  then `h'(r) ≥ 2εαr e^{-αr²}`, which is positive when `ε, α, r > 0`
  (`outward_deriv_ge`, `outward_deriv_pos`). Here `h(s)` stands for `H(y + s u)` along a
  unit direction `u`; the passage from `H ≤ -εV` on the annulus to this one-variable
  hypothesis is not proved here.
* The second derivative test used to exclude an interior maximum, in one variable: a
  function differentiable near `x` whose derivative has positive derivative at `x` has no
  local maximum at `x` (`not_isLocalMax_of_second_deriv_pos`).
* The two elementary steps of `#positive-part`: `λG ≤ X ≤ 0` with `λ > 0`, `G ≥ 0` forces
  `G = 0` (`energy_eq_zero`, applied with `G = ∫|∇w|²`), and the derivative of
  `max(g, 0)` at a point where `g ≠ 0` (`hasDerivAt_posPart_of_pos`,
  `hasDerivAt_posPart_of_neg`).

Not proved here: the multivariable maximum principle on the annulus (that `H + εV` has no
positive interior maximum because `L(H + εV) > 0`), the choice of `ε` on the inner sphere,
the weak (Sobolev) comparison, and the integrals themselves. The original argument is due to
E. Hopf; the page's presentation is the Stacks project's.
-/

namespace RicciFlow.Analysis.HopfExponentialBarrier

open Filter Topology

/-- Along the coordinate line `t ↦ ξ + t eᵢ`, the squared Euclidean length is the
quadratic polynomial `|ξ|² + 2tξᵢ + t²`. -/
theorem sum_line_sq {n : ℕ} (ξ : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ∑ k, (ξ + t • Pi.single i 1 : Fin n → ℝ) k ^ 2 =
      (∑ k, ξ k ^ 2) + 2 * t * ξ i + t ^ 2 := by
  have hk : ∀ k, (ξ + t • Pi.single i 1 : Fin n → ℝ) k ^ 2 =
      ξ k ^ 2 + (if k = i then 2 * t * ξ i + t ^ 2 else 0) := by
    intro k
    by_cases h : k = i
    · subst h
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        ite_true]
      ring
    · simp [h]
  simp only [hk, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The derivative at `t = 0` of `t ↦ |ξ|² + 2tξᵢ + t²` is `2ξᵢ`. -/
theorem hasDerivAt_line_quadratic {n : ℕ} (ξ : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => (∑ k, ξ k ^ 2) + 2 * t * ξ i + t ^ 2) (2 * ξ i) 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (ξ i)).const_add
    (∑ k, ξ k ^ 2)).add ((hasDerivAt_id (0 : ℝ)).pow 2)
  convert h using 1
  · funext t
    simp only [Pi.add_apply, Pi.pow_apply, id]
  · simp

/-- **First partial derivative of the barrier.** For `V(ξ) = exp(-α|ξ|²) - exp(-αr²)`,
the derivative along the coordinate line `t ↦ ξ + t eᵢ` at `t = 0` is
`∂ᵢV(ξ) = -2αξᵢ exp(-α|ξ|²)`. The constant `exp(-αr²)` does not contribute. No sign
assumption on `α` or `r` is needed. -/
theorem hasDerivAt_barrier_line {n : ℕ} (α r : ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    HasDerivAt
      (fun t : ℝ =>
        Real.exp (-α * ∑ k, (ξ + t • Pi.single i 1 : Fin n → ℝ) k ^ 2) -
          Real.exp (-α * r ^ 2))
      (-2 * α * ξ i * Real.exp (-α * ∑ k, ξ k ^ 2)) 0 := by
  simp only [sum_line_sq]
  have h := (((hasDerivAt_line_quadratic ξ i).const_mul (-α)).exp).sub_const
    (Real.exp (-α * r ^ 2))
  convert h using 1
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  ring

/-- **Second partial derivatives of the barrier.** Differentiate the first partial
`∂ⱼV(ξ) = -2αξⱼ exp(-α|ξ|²)` along the line `t ↦ ξ + t eᵢ`: at `t = 0` the derivative is
`∂ᵢ∂ⱼV(ξ) = (4α²ξᵢξⱼ - 2αδᵢⱼ) exp(-α|ξ|²)`, where `δᵢⱼ` is written `if i = j then 1 else 0`.
The term `-2αδᵢⱼ` comes from differentiating the factor `ξⱼ`, the term `4α²ξᵢξⱼ` from the
exponential. -/
theorem hasDerivAt_barrier_partial_line {n : ℕ} (α : ℝ) (ξ : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt
      (fun t : ℝ =>
        -2 * α * (ξ + t • Pi.single i 1 : Fin n → ℝ) j *
          Real.exp (-α * ∑ k, (ξ + t • Pi.single i 1 : Fin n → ℝ) k ^ 2))
      ((4 * α ^ 2 * ξ i * ξ j - 2 * α * (if i = j then 1 else 0)) *
        Real.exp (-α * ∑ k, ξ k ^ 2)) 0 := by
  have hcoord : ∀ t : ℝ, (ξ + t • Pi.single i 1 : Fin n → ℝ) j =
      ξ j + t * (if i = j then 1 else 0) := by
    intro t
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]
  simp only [hcoord, sum_line_sq]
  have h1 : HasDerivAt (fun t : ℝ => -2 * α * (ξ j + t * (if i = j then 1 else 0)))
      (-2 * α * (if i = j then 1 else 0)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add
      (ξ j)).const_mul (-2 * α)
    convert h using 1 <;> simp
  have h := h1.mul ((hasDerivAt_line_quadratic ξ i).const_mul (-α)).exp
  convert h using 1
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  ring

/-- **The operator applied to the barrier.** Insert the derivative values of
`hasDerivAt_barrier_line` and `hasDerivAt_barrier_partial_line` into
`LV = aⁱʲ∂ᵢⱼV + cⁱ∂ᵢV`. Then
`LV = exp(-α|ξ|²) (4α² aⁱʲξᵢξⱼ - 2α(tr a + cⁱξᵢ))`, i.e. the page's identity
`e^{α|ξ|²} LV = 4α² aⁱʲξᵢξⱼ - 2α(tr a + cⁱξᵢ)`. This is algebra; no symmetry or sign of
`a` is used. -/
theorem operator_barrier_eq {n : ℕ} (a : Fin n → Fin n → ℝ) (c ξ : Fin n → ℝ) (α : ℝ) :
    (∑ i, ∑ j, a i j *
        ((4 * α ^ 2 * ξ i * ξ j - 2 * α * (if i = j then 1 else 0)) *
          Real.exp (-α * ∑ k, ξ k ^ 2))) +
      (∑ i, c i * (-2 * α * ξ i * Real.exp (-α * ∑ k, ξ k ^ 2))) =
    Real.exp (-α * ∑ k, ξ k ^ 2) *
      (4 * α ^ 2 * (∑ i, ∑ j, a i j * ξ i * ξ j) - 2 * α * ((∑ i, a i i) + ∑ i, c i * ξ i)) := by
  set E := Real.exp (-α * ∑ k, ξ k ^ 2)
  have key : ∀ i j, a i j * ((4 * α ^ 2 * ξ i * ξ j - 2 * α * (if i = j then 1 else 0)) * E) =
      E * (4 * α ^ 2) * (a i j * ξ i * ξ j) - E * (2 * α) * (if i = j then a i j else 0) := by
    intro i j
    split_ifs <;> ring
  have key2 : ∀ i, c i * (-2 * α * ξ i * E) = -(E * (2 * α)) * (c i * ξ i) := by
    intro i
    ring
  simp only [key, key2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- **The choice of `α`.** Suppose at the point `ξ` the quadratic form of `a` is at least
`λ|ξ|²` with `λ > 0` (ellipticity), `|ξ| ≥ r/2` with `r > 0` (the annulus avoids the
center), `tr a ≤ Λ` with `Λ ≥ 0`, and `|cⁱξᵢ| ≤ K`. If `α > 2(Λ + K)/(λr²)`, then
`4α² aⁱʲξᵢξⱼ - 2α(tr a + cⁱξᵢ) > 0`.

The decisive calculation: ellipticity and `|ξ|² ≥ r²/4` give
`4α² aⁱʲξᵢξⱼ ≥ α²λr²`; the trace and drift bounds give `2α(tr a + cⁱξᵢ) ≤ 2α(Λ + K)`
(here `α > 0`, which follows from `Λ + K ≥ 0`); and `α > 2(Λ + K)/(λr²)` says exactly
`2α(Λ + K) < α²λr²`. -/
theorem bracket_pos {n : ℕ} (a : Fin n → Fin n → ℝ) (c ξ : Fin n → ℝ) {lam r Λ K α : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hΛ : 0 ≤ Λ)
    (hell : lam * (∑ i, ξ i ^ 2) ≤ (∑ i, ∑ j, a i j * ξ i * ξ j))
    (hann : r / 2 ≤ Real.sqrt (∑ i, ξ i ^ 2))
    (htr : (∑ i, a i i) ≤ Λ) (hc : |∑ i, c i * ξ i| ≤ K)
    (hα : 2 * (Λ + K) / (lam * r ^ 2) < α) :
    0 < 4 * α ^ 2 * (∑ i, ∑ j, a i j * ξ i * ξ j) -
      2 * α * ((∑ i, a i i) + ∑ i, c i * ξ i) := by
  set Q := ∑ i, ∑ j, a i j * ξ i * ξ j
  set S := ∑ i, ξ i ^ 2
  set B := ∑ i, c i * ξ i
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)
  have hS : (r / 2) ^ 2 ≤ S := (Real.le_sqrt (by positivity) hS0).mp hann
  have hK : 0 ≤ K := (abs_nonneg B).trans hc
  have hB : B ≤ K := (abs_le.mp hc).2
  have hlr : 0 < lam * r ^ 2 := by positivity
  have hα' : 2 * (Λ + K) < α * (lam * r ^ 2) := (div_lt_iff₀ hlr).mp hα
  have hαpos : 0 < α := by
    by_contra hcon
    have h0 := not_lt.mp hcon
    nlinarith
  have hQ : lam * (r / 2) ^ 2 ≤ Q := le_trans (mul_le_mul_of_nonneg_left hS hlam.le) hell
  have h1 : α ^ 2 * (lam * r ^ 2) ≤ 4 * α ^ 2 * Q := by nlinarith [sq_nonneg α]
  have h2 : 2 * α * ((∑ i, a i i) + B) ≤ 2 * α * (Λ + K) :=
    mul_le_mul_of_nonneg_left (add_le_add htr hB) (by positivity)
  have h3 : 2 * α * (Λ + K) < α ^ 2 * (lam * r ^ 2) := by
    have := mul_lt_mul_of_pos_left hα' hαpos
    nlinarith
  linarith

/-- **The barrier is a strict subsolution on the annulus.** Under the hypotheses of
`bracket_pos`, the operator `LV = aⁱʲ∂ᵢⱼV + cⁱ∂ᵢV`, with the derivative values of
`hasDerivAt_barrier_line` and `hasDerivAt_barrier_partial_line`, is strictly positive:
`LV > 0`. (Sign convention: "subsolution" here means `LV > 0`.) -/
theorem operator_barrier_pos {n : ℕ} (a : Fin n → Fin n → ℝ) (c ξ : Fin n → ℝ)
    {lam r Λ K α : ℝ} (hlam : 0 < lam) (hr : 0 < r) (hΛ : 0 ≤ Λ)
    (hell : lam * (∑ i, ξ i ^ 2) ≤ (∑ i, ∑ j, a i j * ξ i * ξ j))
    (hann : r / 2 ≤ Real.sqrt (∑ i, ξ i ^ 2))
    (htr : (∑ i, a i i) ≤ Λ) (hc : |∑ i, c i * ξ i| ≤ K)
    (hα : 2 * (Λ + K) / (lam * r ^ 2) < α) :
    0 < (∑ i, ∑ j, a i j *
        ((4 * α ^ 2 * ξ i * ξ j - 2 * α * (if i = j then 1 else 0)) *
          Real.exp (-α * ∑ k, ξ k ^ 2))) +
      (∑ i, c i * (-2 * α * ξ i * Real.exp (-α * ∑ k, ξ k ^ 2))) := by
  rw [operator_barrier_eq]
  exact mul_pos (Real.exp_pos _) (bracket_pos a c ξ hlam hr hΛ hell hann htr hc hα)

/-- **The barrier is positive inside the ball.** If `α > 0` and `|ξ| < r`, then
`V(ξ) = exp(-α|ξ|²) - exp(-αr²) > 0`, because `t ↦ exp(-αt)` is strictly decreasing. -/
theorem barrier_pos {n : ℕ} {α r : ℝ} (ξ : Fin n → ℝ) (hα : 0 < α)
    (h : Real.sqrt (∑ i, ξ i ^ 2) < r) :
    0 < Real.exp (-α * ∑ i, ξ i ^ 2) - Real.exp (-α * r ^ 2) := by
  have hr : 0 < r := lt_of_le_of_lt (Real.sqrt_nonneg _) h
  have hS : ∑ i, ξ i ^ 2 < r ^ 2 := (Real.sqrt_lt' hr).mp h
  have := mul_lt_mul_of_pos_left hS hα
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

/-- **The barrier vanishes on the outer sphere.** If `|ξ| = r`, then `V(ξ) = 0`, for every
`α`. -/
theorem barrier_eq_zero {n : ℕ} (α : ℝ) {r : ℝ} (ξ : Fin n → ℝ)
    (h : Real.sqrt (∑ i, ξ i ^ 2) = r) :
    Real.exp (-α * ∑ i, ξ i ^ 2) - Real.exp (-α * r ^ 2) = 0 := by
  rw [← h, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)), sub_self]

/-- **Radial derivative of the barrier.** The radial profile
`v(s) = exp(-αs²) - exp(-αr²)` has derivative `v'(r) = -2αr exp(-αr²)` at the outer radius
`s = r`. -/
theorem hasDerivAt_barrier_radial (α r : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-α * s ^ 2) - Real.exp (-α * r ^ 2))
      (-2 * α * r * Real.exp (-α * r ^ 2)) r := by
  have h := (((hasDerivAt_pow 2 r).const_mul (-α)).exp).sub_const (Real.exp (-α * r ^ 2))
  convert h using 1
  norm_num
  ring

/-- **The outward derivative bound (one variable).** Let `r > 0` and let `h` be
differentiable at `r` with `h(r) = 0` and `h(s) ≤ -ε v(s)` for `s ∈ [r/2, r]`, where
`v(s) = exp(-αs²) - exp(-αr²)`. Then `h'(r) ≥ 2εαr exp(-αr²)`.

Proof: `g = h + εv` satisfies `g ≤ 0 = g(r)` on `[r/2, r]`, so its left difference
quotients at `r` are nonnegative and `g'(r) = h'(r) - 2εαr exp(-αr²) ≥ 0`. No sign of `ε`
or `α` is used here; see `outward_deriv_pos` for the positive bound. -/
theorem outward_deriv_ge {ε α r h' : ℝ} {h : ℝ → ℝ} (hr : 0 < r) (hr0 : h r = 0)
    (hle : ∀ s ∈ Set.Icc (r / 2) r,
      h s ≤ -ε * (Real.exp (-α * s ^ 2) - Real.exp (-α * r ^ 2)))
    (hd : HasDerivAt h h' r) :
    2 * ε * α * r * Real.exp (-α * r ^ 2) ≤ h' := by
  set g : ℝ → ℝ := fun s => h s + ε * (Real.exp (-α * s ^ 2) - Real.exp (-α * r ^ 2))
  have hg : HasDerivAt g (h' + ε * (-2 * α * r * Real.exp (-α * r ^ 2))) r :=
    hd.add ((hasDerivAt_barrier_radial α r).const_mul ε)
  have ht := (hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsLT_le_nhdsNE r)
  have hev : ∀ᶠ s in 𝓝[<] r, 0 ≤ slope g r s := by
    filter_upwards [Ioo_mem_nhdsLT (show r / 2 < r by linarith)] with s hs
    rw [slope_def_field]
    have hgs : g s ≤ 0 := by
      have := hle s ⟨hs.1.le, hs.2.le⟩
      simp only [g]
      linarith
    have hgr : g r = 0 := by simp [g, hr0]
    rw [hgr, sub_zero]
    exact div_nonneg_of_nonpos hgs (by linarith [hs.2])
  have := ge_of_tendsto ht hev
  linarith

/-- **The Hopf conclusion: a positive outward derivative.** Under the hypotheses of
`outward_deriv_ge` with `ε > 0` and `α > 0`, the outward derivative is strictly positive:
`h'(r) ≥ 2εαr exp(-αr²) > 0`. -/
theorem outward_deriv_pos {ε α r h' : ℝ} {h : ℝ → ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hr : 0 < r) (hr0 : h r = 0)
    (hle : ∀ s ∈ Set.Icc (r / 2) r,
      h s ≤ -ε * (Real.exp (-α * s ^ 2) - Real.exp (-α * r ^ 2)))
    (hd : HasDerivAt h h' r) :
    0 < h' :=
  lt_of_lt_of_le (by positivity) (outward_deriv_ge hr hr0 hle hd)

/-- **Second derivative test (one variable).** Let `f` have derivative `f'(y)` at every `y`
near `x`, and let `f'` have derivative `f'' > 0` at `x`. Then `x` is not a local maximum of
`f`.

Proof: at a local maximum `f'(x) = 0`, so the second derivative test makes `x` also a local
minimum; then `f` is constant near `x`, hence `f'` vanishes near `x` and `f'' = 0`. -/
theorem not_isLocalMax_of_second_deriv_pos {f f' : ℝ → ℝ} {x f'' : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y) (hf' : HasDerivAt f' f'' x) (hpos : 0 < f'') :
    ¬ IsLocalMax f x := by
  intro hmax
  have hd0 : HasDerivAt f (f' x) x := hf.self_of_nhds
  have hfx : f' x = 0 := hmax.hasDerivAt_eq_zero hd0
  have hderiv : deriv f =ᶠ[𝓝 x] f' := hf.mono fun y hy => hy.deriv
  have hdd : HasDerivAt (deriv f) f'' x := hf'.congr_of_eventuallyEq hderiv
  have hmin : IsLocalMin f x :=
    isLocalMin_of_deriv_deriv_pos (by rw [hdd.deriv]; exact hpos) (by rw [hd0.deriv, hfx])
      hd0.continuousAt
  have hconst : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [show ∀ᶠ y in 𝓝 x, f x ≤ f y from hmin,
      show ∀ᶠ y in 𝓝 x, f y ≤ f x from hmax] with y h1 h2
    exact le_antisymm h2 h1
  have h0 : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] deriv f := by
    filter_upwards [hconst.deriv] with y hy
    rw [hy, deriv_const]
  have hz : HasDerivAt (fun _ => (0 : ℝ)) f'' x := hdd.congr_of_eventuallyEq h0
  have := hz.unique (hasDerivAt_const x (0 : ℝ))
  linarith

/-- **The energy step of `#positive-part`.** If `λ > 0`, `G ≥ 0` and `λG ≤ X ≤ 0`, then
`G = 0`. On the page `G = ∫_B |∇w|²` for the positive part `w = max(u - H, 0)` and
`X = ∫_B A∇(u - H)·∇w`; the integral inequalities themselves are not proved here. -/
theorem energy_eq_zero {lam G X : ℝ} (hlam : 0 < lam) (hG : 0 ≤ G) (h1 : lam * G ≤ X)
    (h2 : X ≤ 0) : G = 0 :=
  le_antisymm (by nlinarith) hG

/-- **Derivative of the positive part where `g > 0`.** If `g` has derivative `g'` at `x` and
`g(x) > 0`, then `max(g, 0)` agrees with `g` near `x` and has derivative `g'` there. -/
theorem hasDerivAt_posPart_of_pos {g : ℝ → ℝ} {g' x : ℝ} (hd : HasDerivAt g g' x)
    (hpos : 0 < g x) : HasDerivAt (fun y => max (g y) 0) g' x := by
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
  exact max_eq_left hy.le

/-- **Derivative of the positive part where `g < 0`.** If `g` has a derivative at `x` and
`g(x) < 0`, then `max(g, 0)` vanishes near `x` and has derivative `0` there. -/
theorem hasDerivAt_posPart_of_neg {g : ℝ → ℝ} {g' x : ℝ} (hd : HasDerivAt g g' x)
    (hneg : g x < 0) : HasDerivAt (fun y => max (g y) 0) 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hneg)] with y hy
  exact max_eq_right hy.le

end RicciFlow.Analysis.HopfExponentialBarrier
