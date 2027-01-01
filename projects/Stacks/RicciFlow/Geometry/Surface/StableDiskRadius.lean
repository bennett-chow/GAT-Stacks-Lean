/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The radius bound for a stable minimal disk: the one-dimensional calculations

Source: *Why a stable disk cannot reach very far*,
`threetheorems/foundations/cusp-disks/stable-disk-radius.html` (sections `#conformal-path`,
`#conformal-arclength`, `#surface-stability-inequality`,
`#proof-differentiate-area-density-twice`).

Let `Σ` be a two-sided stable minimal surface in a Riemannian three-manifold whose scalar
curvature satisfies `R ≥ 2c > 0`. The page shows that a shortest path from an interior point
to the boundary has original length `L` with `c L² ≤ 4π²/3`, so `L ≤ 2π / √(3c)`. For the
surgery neck, `c = 1/4` and the bound is `4π/√3 < 8`.

This file proves the finite-dimensional and one-variable steps of that argument. The
geometric inputs (the second variation of area, the Gauss equation, the first Dirichlet
eigenfunction `u`, the conformal metric `h = u² g`, the geodesic second variation in `h`)
enter as real-number hypotheses; they are **not proved here**.

* `areaDensity_ratio`, `hasDerivAt_deriv_exp_half`: the area density `J = √det G` satisfies
  `J''/J = ½ tr G'' − ½ tr (G')² + ¼ (tr G')²`, and with `G' = 2η II`, `tr G' = 0` this is
  `|∇η|² − (|II|² + Ric(ν,ν)) η²`.
* `gauss_trace`, `half_scalar_add_ge`: `|II|² + Ric(ν,ν) = ½ (R + |II|²) − K` and
  `½ (R + |II|²) ≥ c`.
* `hasDerivAt_sqrt_mul`, `arclength_change`: for `f = √u φ`,
  `df/ds = √u (φ' + ½ β' φ)` with `β = log u`; and the change `dσ = u ds` of arclength.
* `square_completion`, `index_integrand_le`: the square completion with constant `4/3`.
* `integral_sine_test`, `sq_length_le_of_sine_test`, `length_le_of_sine_test`,
  `neck_length_lt_eight`: the sine test and the resulting length bounds.

Credit: the argument follows the page (team exposition building on Schoen–Yau and
Fischer-Colbrie); Ziyang Qin's `DifferentialGeometry` library was not needed for these
real-variable steps.
-/

namespace RicciFlow.Geometry.StableDiskRadius

open Real

/-! ## The square completion -/

/-- **Square completion with constant `4/3`.** For reals `p` (playing `φ'`), `b` (playing
`β'`), `φ`, `c` and a bound `g ≥ |b|` (playing `|∇β|`),
`(p + bφ/2)² − (c + g²) φ² ≤ (4/3) p² − c φ²`.

The hypothesis `|b| ≤ g` gives `b² φ² ≤ g² φ²`; the rest is
`p X − ¾ X² ≤ p²/3` for `X = bφ`, i.e. `(1/3)(p − (3/2)X)² ≥ 0`. -/
theorem square_completion (p b φ c g : ℝ) (hb : |b| ≤ g) :
    (p + b * φ / 2) ^ 2 - (c + g ^ 2) * φ ^ 2 ≤ 4 / 3 * p ^ 2 - c * φ ^ 2 := by
  have hbg : b ^ 2 ≤ g ^ 2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg b) hb 2
  nlinarith [sq_nonneg (p - 3 / 2 * (b * φ)), mul_le_mul_of_nonneg_right hbg (sq_nonneg φ)]

/-- **The constant `4/3` is sharp.** When `b φ = 2p/3` and `g = |b|`, the square completion
`square_completion` is an equality. -/
theorem square_completion_eq (p b φ c : ℝ) (h : b * φ = 2 * p / 3) :
    (p + b * φ / 2) ^ 2 - (c + |b| ^ 2) * φ ^ 2 = 4 / 3 * p ^ 2 - c * φ ^ 2 := by
  rw [sq_abs]
  linear_combination (-(3 / 4) * (b * φ - 2 * p / 3)) * h

/-! ## The change of arclength -/

/-- **Derivative of the amplitude `f = √u φ`.** If `u(s) > 0` and `u`, `φ` are
differentiable at `s`, then with `β = log u`,
`(√u φ)'(s) = √u(s) (φ'(s) + ½ β'(s) φ(s))`.

Positivity of `u(s)` is used both for the derivative of `√u` and for `β' = u'/u`. -/
theorem hasDerivAt_sqrt_mul (u φ : ℝ → ℝ) (s : ℝ) (hu : 0 < u s)
    (hud : DifferentiableAt ℝ u s) (hφ : DifferentiableAt ℝ φ s) :
    HasDerivAt (fun t => Real.sqrt (u t) * φ t)
      (Real.sqrt (u s) * (deriv φ s + deriv (Real.log ∘ u) s * φ s / 2)) s := by
  have hu0 : u s ≠ 0 := hu.ne'
  have h1 := (hud.hasDerivAt.sqrt hu0).mul hφ.hasDerivAt
  have hlog : deriv (Real.log ∘ u) s = deriv u s / u s :=
    show deriv (fun x => Real.log (u x)) s = _ from deriv.log hud hu0
  have hs : 0 < Real.sqrt (u s) := Real.sqrt_pos.2 hu
  have hss : Real.sqrt (u s) * Real.sqrt (u s) = u s := Real.mul_self_sqrt hu.le
  have hq : deriv u s / u s = deriv u s / (Real.sqrt (u s) * Real.sqrt (u s)) := by rw [hss]
  convert h1 using 1
  rw [hlog, hq]
  field_simp
  ring

/-- **Change of arclength `dσ = u ds`.** For `u > 0`:
`(√u q)² / u = q²`, so `(df/dσ)² dσ = (φ' + ½β'φ)² ds` when `df/ds = √u q`; and
`K_h (√u φ)² u = u² K_h φ²`, so `K_h f² dσ = u² K_h φ² ds`. -/
theorem arclength_change (u q φ Kh : ℝ) (hu : 0 < u) :
    (Real.sqrt u * q) ^ 2 / u = q ^ 2 ∧
      Kh * (Real.sqrt u * φ) ^ 2 * u = u ^ 2 * Kh * φ ^ 2 := by
  constructor
  · rw [mul_pow, Real.sq_sqrt hu.le]
    field_simp
  · rw [mul_pow, Real.sq_sqrt hu.le]
    ring

/-- **The index integrand in original arclength.** Write `dφ` for `φ'`, `dβ` for `β'` and
`g` for `|∇β|`. If `|β'| ≤ |∇β|` (unit speed) and the conformal curvature satisfies
`u² K_h ≥ c + |∇β|²`, then
`(φ' + ½β'φ)² − u² K_h φ² ≤ (4/3)(φ')² − c φ²`.

The curvature hypothesis bounds the `φ²` term (multiplied by `φ² ≥ 0`); then
`square_completion` uses `|β'| ≤ |∇β|`. -/
theorem index_integrand_le (φ dφ dβ g c u Kh : ℝ) (hb : |dβ| ≤ g)
    (hK : c + g ^ 2 ≤ u ^ 2 * Kh) :
    (dφ + dβ * φ / 2) ^ 2 - u ^ 2 * Kh * φ ^ 2 ≤ 4 / 3 * dφ ^ 2 - c * φ ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_right hK (sq_nonneg φ)
  have h2 := square_completion dφ dβ φ c g hb
  linarith

/-! ## The sine test -/

/-- Half-period integral of `cos²`: `∫₀ᴸ cos²(πs/L) ds = L/2`. -/
theorem integral_cos_sq_half (L : ℝ) (hL : 0 < L) :
    ∫ s in (0 : ℝ)..L, Real.cos (Real.pi * s / L) ^ 2 = L / 2 := by
  have hc : Real.pi / L ≠ 0 := by positivity
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := L)
    (fun x => Real.cos x ^ 2) hc
  have e : ∀ s, Real.pi * s / L = Real.pi / L * s := fun s => by ring
  simp_rw [e]
  rw [h, mul_zero, div_mul_cancel₀ _ hL.ne', integral_cos_sq]
  simp only [Real.sin_pi, Real.sin_zero, mul_zero, sub_zero, zero_add, smul_eq_mul]
  field_simp

/-- Half-period integral of `sin²`: `∫₀ᴸ sin²(πs/L) ds = L/2`. -/
theorem integral_sin_sq_half (L : ℝ) (hL : 0 < L) :
    ∫ s in (0 : ℝ)..L, Real.sin (Real.pi * s / L) ^ 2 = L / 2 := by
  have hc : Real.pi / L ≠ 0 := by positivity
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := L)
    (fun x => Real.sin x ^ 2) hc
  have e : ∀ s, Real.pi * s / L = Real.pi / L * s := fun s => by ring
  simp_rw [e]
  rw [h, mul_zero, div_mul_cancel₀ _ hL.ne', integral_sin_sq]
  simp only [Real.sin_pi, Real.sin_zero, zero_mul, sub_zero, zero_add, smul_eq_mul]
  field_simp

/-- **The sine test.** For `L > 0` and `φ(s) = sin(πs/L)`, so `φ'(s) = (π/L) cos(πs/L)`,
`∫₀ᴸ ((4/3)(φ')² − c φ²) ds = 2π²/(3L) − cL/2`,
because the half-period integrals of `cos²` and `sin²` both equal `L/2`. -/
theorem integral_sine_test (L c : ℝ) (hL : 0 < L) :
    ∫ s in (0 : ℝ)..L, (4 / 3 * (Real.pi / L * Real.cos (Real.pi * s / L)) ^ 2
      - c * Real.sin (Real.pi * s / L) ^ 2) = 2 * Real.pi ^ 2 / (3 * L) - c * L / 2 := by
  have hfun : ∀ s, 4 / 3 * (Real.pi / L * Real.cos (Real.pi * s / L)) ^ 2
      - c * Real.sin (Real.pi * s / L) ^ 2 = 4 / 3 * (Real.pi / L) ^ 2 *
        Real.cos (Real.pi * s / L) ^ 2 - c * Real.sin (Real.pi * s / L) ^ 2 :=
    fun s => by ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq_half L hL, integral_sin_sq_half L hL]
  · field_simp
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- **Squared length bound.** If the index form is nonnegative on the sine test function
(stability of the path in the conformal metric, rewritten in original arclength), then
`c L² ≤ 4π²/3`. Only `L > 0` is used; no sign of `c` is needed here. -/
theorem sq_length_le_of_sine_test (L c : ℝ) (hL : 0 < L)
    (h : 0 ≤ ∫ s in (0 : ℝ)..L, (4 / 3 * (Real.pi / L * Real.cos (Real.pi * s / L)) ^ 2
      - c * Real.sin (Real.pi * s / L) ^ 2)) :
    c * L ^ 2 ≤ 4 * Real.pi ^ 2 / 3 := by
  rw [integral_sine_test L c hL] at h
  have e : (2 * Real.pi ^ 2 / (3 * L) - c * L / 2) * (2 * L)
      = 4 * Real.pi ^ 2 / 3 - c * L ^ 2 := by
    field_simp
    ring
  have hm := mul_nonneg h (by positivity : (0 : ℝ) ≤ 2 * L)
  linarith

/-- **The intrinsic radius bound.** If `c > 0` and the index form is nonnegative on the sine
test function, then `L ≤ 2π / √(3c)`. Positivity of `c` is used to take the square root. -/
theorem length_le_of_sine_test (L c : ℝ) (hL : 0 < L) (hc : 0 < c)
    (h : 0 ≤ ∫ s in (0 : ℝ)..L, (4 / 3 * (Real.pi / L * Real.cos (Real.pi * s / L)) ^ 2
      - c * Real.sin (Real.pi * s / L) ^ 2)) :
    L ≤ 2 * Real.pi / Real.sqrt (3 * c) := by
  have hb := sq_length_le_of_sine_test L c hL h
  have hs : 0 < Real.sqrt (3 * c) := Real.sqrt_pos.2 (by positivity)
  have hss : Real.sqrt (3 * c) * Real.sqrt (3 * c) = 3 * c := Real.mul_self_sqrt (by positivity)
  rw [le_div_iff₀ hs]
  by_contra hcon
  have hlt := mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (not_le.mp hcon)
  have e : L * Real.sqrt (3 * c) * (L * Real.sqrt (3 * c)) = 3 * (c * L ^ 2) := by
    rw [show L * Real.sqrt (3 * c) * (L * Real.sqrt (3 * c))
      = L ^ 2 * (Real.sqrt (3 * c) * Real.sqrt (3 * c)) by ring, hss]
    ring
  nlinarith

/-- **The surgery neck.** With scalar curvature at least `½`, i.e. `c = 1/4`, the length is
at most `4π/√3`, and `4π/√3 < 8` (since `π < 3.15` and `√3 > 1.7`). -/
theorem neck_length_lt_eight (L : ℝ) (hL : 0 < L)
    (h : 0 ≤ ∫ s in (0 : ℝ)..L, (4 / 3 * (Real.pi / L * Real.cos (Real.pi * s / L)) ^ 2
      - 1 / 4 * Real.sin (Real.pi * s / L) ^ 2)) :
    L ≤ 4 * Real.pi / Real.sqrt 3 ∧ 4 * Real.pi / Real.sqrt 3 < 8 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · have hb := length_le_of_sine_test L (1 / 4) hL (by norm_num) h
    have hq : Real.sqrt (3 * (1 / 4)) = Real.sqrt 3 / 2 := by
      rw [show (3 : ℝ) * (1 / 4) = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hq] at hb
    calc L ≤ 2 * Real.pi / (Real.sqrt 3 / 2) := hb
      _ = 4 * Real.pi / Real.sqrt 3 := by field_simp; ring
  · have h17 : (1.7 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    rw [div_lt_iff₀ h3]
    nlinarith [Real.pi_lt_d2]

/-! ## The area density and the Gauss trace -/

/-- **Second derivative of `J = exp(ℓ/2)`.** Let `ℓ = log det G` along a variation, with
derivative `ℓ'` everywhere and `ℓ'' (t₀) = ℓ₂`. Then `J = exp(ℓ/2)` (which is `√det G`
when `det G > 0`; that identification is not proved here) satisfies
`J''(t₀) = J(t₀) (ℓ₂/2 + (ℓ'(t₀)/2)²)`, i.e. `J''/J = (log J)'' + ((log J)')²`. -/
theorem hasDerivAt_deriv_exp_half (ℓ ℓ' : ℝ → ℝ) (ℓ₂ t₀ : ℝ)
    (hℓ : ∀ t, HasDerivAt ℓ (ℓ' t) t) (hℓ' : HasDerivAt ℓ' ℓ₂ t₀) :
    HasDerivAt (deriv fun t => Real.exp (ℓ t / 2))
      (Real.exp (ℓ t₀ / 2) * (ℓ₂ / 2 + (ℓ' t₀ / 2) ^ 2)) t₀ := by
  have hd : (deriv fun t => Real.exp (ℓ t / 2)) = fun t => Real.exp (ℓ t / 2) * (ℓ' t / 2) := by
    funext t
    exact ((hℓ t).div_const 2).exp.deriv
  rw [hd]
  have h1 : HasDerivAt (fun t => Real.exp (ℓ t / 2)) (Real.exp (ℓ t₀ / 2) * (ℓ' t₀ / 2)) t₀ :=
    ((hℓ t₀).div_const 2).exp
  convert h1.mul (hℓ'.div_const 2) using 1
  ring

/-- **The area density ratio.** In surface coordinates orthonormal at the point, let
`G₁ = G'(0)` and `½ tr G₂ = ½ tr G''(0)`. With `(log det G)' = tr G₁` and
`(log det G)'' = tr G₂ − tr(G₁²)` at `G = 1` (not proved here), `hasDerivAt_deriv_exp_half`
gives `J''/J = ½ tr G₂ − ½ tr(G₁²) + ¼ (tr G₁)²`. Here:

* `G₁ = 2η II` (normal velocity `ην`), with `|II|² = tr(II²)`;
* `tr G₁ = 0` (minimality) kills the `¼ (tr G₁)²` term;
* `½ tr G₂ = |∇η|² + η²|II|² − η² Ric(ν,ν)` (the page's curvature computation).

Conclusion: `J''/J = |∇η|² − (|II|² + Ric(ν,ν)) η²`. -/
theorem areaDensity_ratio (n : ℕ) (G₁ II : Matrix (Fin n) (Fin n) ℝ)
    (η gradSq normIISq ric halfTrG₂ : ℝ) (hG₁ : G₁ = (2 * η) • II) (hmin : G₁.trace = 0)
    (hII : (II * II).trace = normIISq)
    (hG₂ : halfTrG₂ = gradSq + η ^ 2 * normIISq - η ^ 2 * ric) :
    halfTrG₂ - (G₁ * G₁).trace / 2 + G₁.trace ^ 2 / 4
      = gradSq - (normIISq + ric) * η ^ 2 := by
  rw [hmin]
  subst hG₁ hII hG₂
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- **Gauss trace.** At a point of a minimal surface in a three-manifold, with principal
curvatures `κ, −κ`: `|II|² = 2κ²`, `K = sec(e₁,e₂) − κ²` (Gauss equation) and
`R/2 = sec(e₁,e₂) + Ric(ν,ν)` (scalar trace) give
`|II|² + Ric(ν,ν) = ½ (R + |II|²) − K`. -/
theorem gauss_trace (κ sec K R ric normIISq : ℝ) (hII : normIISq = 2 * κ ^ 2)
    (hK : K = sec - κ ^ 2) (hR : R / 2 = sec + ric) :
    normIISq + ric = (R + normIISq) / 2 - K := by
  subst hII hK
  linarith

/-- **Scalar curvature lower bound.** If `|II|² = 2κ²` and `R ≥ 2c`, then
`½ (R + |II|²) ≥ c`; the hypothesis `|II|² = 2κ²` supplies `|II|² ≥ 0`. -/
theorem half_scalar_add_ge (κ c R normIISq : ℝ) (hII : normIISq = 2 * κ ^ 2)
    (hR : 2 * c ≤ R) : c ≤ (R + normIISq) / 2 := by
  subst hII
  nlinarith [sq_nonneg κ]

end RicciFlow.Geometry.StableDiskRadius
