/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Changing the normal label with small energy

This file checks the elementary calculations behind three explanatory steps of the page
"Changing the normal label with small energy" of the Geometry, Analysis, and Topology Stacks
Project (Mean Curvature Flow, Singularities):
<https://ricciflow.org/threetheorems/mean-curvature-flow/singularities/angle.html>.
The page builds a label of the unit normal that switches between `-1` and `1` at small
Dirichlet energy. The page says this is the role of the alternating functions in
Sun–Wang–Xue, Lemma 4.2 and Proposition 5.3.

**The spherical average.** On the unit sphere let `z` be the height and `F` a profile in `z`.
Its energy is `∫ (1 - z²) F'(z)² dz`. Put `z = tanh y`, so `dz = (1 - tanh² y) dy`. Then
`(1 - z²) F'(z)² dz = (F'(tanh y) (1 - tanh² y))² dy`, and the right side is the square of
`d/dy F(tanh y)`. `arctanh_energy` proves this change of variables on the window
`y ∈ [-K, K]`, that is `z ∈ [-tanh K, tanh K]`, for a function `F'` continuous there (`F'` plays
the role of the derivative of the profile). The page states the whole-line identity
`∫_{-1}^{1} (1 - z²) F'(z)² dz = ∫_ℝ |d/dy F(tanh y)|² dy`. It is the limit `K → ∞` of
this one and is not proved here. `scaled_profile_energy` proves that the rescaled profile
`ψ(y / K)`, whose derivative is `ψ'(y / K) / K`, has energy `(1 / K) ∫_{-1}^{1} ψ'²` on
`[-K, K]`.

**The catenoid.** The catenoid piece is `X = a (cosh y cos θ, cosh y sin θ, y)`. The page
gives its partial derivatives `X_y`, `X_θ`, `X_yy`, `X_θθ` and the unit normal `ν`.
`catenoid_frame` checks the algebra of these vectors as written: `|X_y|² = |X_θ|² = a² cosh² y`
and `X_y ⊥ X_θ`, so the induced metric is `a² cosh² y (dy² + dθ²)`; `X_yy + X_θθ = 0`, the
page's criterion for minimality (the inference to `Δ_M X = 0` is not checked); and `ν` is a unit
vector orthogonal to `X_y` and `X_θ`. The vectors are
entered as data, not derived in Lean as derivatives of `X`. In conformal coordinates the
squared gradient of `f = y / K` is `K⁻² / (a² cosh² y)` and the area element is
`a² cosh² y dy dθ`. The factors cancel, and `catenoid_energy` evaluates the remaining
integral `∫_0^{2π} ∫_{-K}^{K} K⁻² dy dθ = 4π / K`.

**The ambient energy.** If `u` is differentiable on `[0, L]` with `L > 0`, then
`∫_0^L u'² ≥ (u(L) - u(0))² / L` (`dirichlet_interval_lower`). The proof expands
`0 ≤ ∫ (u' - m)²` with the mean slope `m = (u(L) - u(0)) / L` and uses the fundamental theorem
of calculus `∫ u' = u(L) - u(0)`. On a vertical segment of length `2aY` with end values
`±Y / K` this gives the lower bound `(2Y / K)² / (2aY)`, and `gap_energy_ratio` simplifies it
to `2Y / (a K²)`.

The same page's Lean companion already contains other steps (the turning trace and the
angular energy); they are not repeated here.
-/

namespace RicciFlow.MeanCurvatureFlow.NormalLabelEnergy

open intervalIntegral

/-- **The Dirichlet energy on a segment controls the jump.** Let `u` have derivative `u' x`
at every point of `[0, L]`, with `L > 0` (a two-sided derivative also at the endpoints, so `u`
is differentiable on an open set containing the segment, as it is for an extension defined on
a neighbourhood of the segment), and let `u'` and `u'²` be integrable on `[0, L]`.
Then the energy `∫_0^L u'²` is at least `(u(L) - u(0))² / L`, with equality for linear `u`.
The derivative hypothesis gives `∫_0^L u' = u(L) - u(0)` by the fundamental theorem of
calculus; the integrability hypotheses justify expanding `∫ (u' - m)² ≥ 0` with the mean slope
`m = (u(L) - u(0)) / L`; and `L > 0` lets us divide by `L`. -/
theorem dirichlet_interval_lower {u u' : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hu : ∀ x ∈ Set.Icc 0 L, HasDerivAt u (u' x) x)
    (hu' : IntervalIntegrable u' MeasureTheory.volume 0 L)
    (hu'2 : IntervalIntegrable (fun x => u' x ^ 2) MeasureTheory.volume 0 L) :
    (u L - u 0) ^ 2 / L ≤ ∫ x in (0 : ℝ)..L, u' x ^ 2 := by
  have hFTC : ∫ x in (0 : ℝ)..L, u' x = u L - u 0 :=
    integral_eq_sub_of_hasDerivAt (by rwa [Set.uIcc_of_le hL.le]) hu'
  set m := (u L - u 0) / L with hm
  have hexp : ∫ x in (0 : ℝ)..L, (u' x - m) ^ 2
      = (∫ x in (0 : ℝ)..L, u' x ^ 2) - 2 * m * (u L - u 0) + m ^ 2 * L := by
    have hfun : (fun x => (u' x - m) ^ 2) = fun x => (u' x ^ 2 - 2 * m * u' x) + m ^ 2 := by
      ext x; ring
    rw [hfun, integral_add (hu'2.sub (hu'.const_mul (2 * m))) intervalIntegrable_const,
      integral_sub hu'2 (hu'.const_mul _), integral_const_mul, hFTC, integral_const]
    simp
    ring
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..L, (u' x - m) ^ 2 :=
    integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hΔ : u L - u 0 = m * L := by rw [hm]; field_simp
  have hlhs : (u L - u 0) ^ 2 / L = m ^ 2 * L := by rw [hΔ]; field_simp
  rw [hlhs]
  rw [hexp, hΔ] at hnn
  nlinarith

/-- The derivative of the hyperbolic tangent: `tanh' y = 1 - tanh² y`. It is the quotient
rule for `sinh / cosh` (with `cosh y > 0`) together with `cosh² - sinh² = 1`. -/
theorem hasDerivAt_tanh (y : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y := by
  have hc := Real.cosh_pos y
  have h := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) hc.ne'
  have heq : Real.sinh / Real.cosh = Real.tanh := by
    ext x; rw [Real.tanh_eq_sinh_div_cosh, Pi.div_apply]
  rw [heq] at h
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- The hyperbolic tangent is continuous, since it is differentiable everywhere. -/
theorem continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_tanh y).continuousAt

/-- The hyperbolic tangent is monotone. We read this off from the monotonicity of its left
inverse `artanh` on `(-1, 1)`, which contains every value of `tanh`. -/
theorem tanh_le_tanh {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  have hx : Real.tanh x ∈ Set.Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
  have hy : Real.tanh y ∈ Set.Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩
  rwa [← Real.artanh_le_artanh_iff hx hy, Real.artanh_tanh, Real.artanh_tanh]

/-- **The energy of a height profile in the coordinate `y = arctanh z`.** Let `K ≥ 0` and let
`F'` be continuous on `[-tanh K, tanh K]`; think of `F'` as the derivative of a profile `F`
of the height `z` on the unit sphere. Then, substituting `z = tanh y` with
`dz = (1 - tanh² y) dy`,
`∫_{-tanh K}^{tanh K} (1 - z²) F'(z)² dz = ∫_{-K}^{K} (F'(tanh y) (1 - tanh² y))² dy`.
The integrand on the right is `|d/dy F(tanh y)|²`. This is the finite-window form of the
page's identity; the page's whole-line version is its limit `K → ∞` and is not proved here.
`K ≥ 0` orients the window, and the continuity of `F'` makes the substitution valid. -/
theorem arctanh_energy {F' : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF' : ContinuousOn F' (Set.Icc (-Real.tanh K) (Real.tanh K))) :
    ∫ z in (-Real.tanh K)..(Real.tanh K), (1 - z ^ 2) * F' z ^ 2
      = ∫ y in (-K)..K, (F' (Real.tanh y) * (1 - Real.tanh y ^ 2)) ^ 2 := by
  have hsub := integral_comp_mul_deriv' (a := -K) (b := K) (f := Real.tanh)
    (f' := fun y => 1 - Real.tanh y ^ 2) (g := fun z => (1 - z ^ 2) * F' z ^ 2)
    (fun y _ => hasDerivAt_tanh y) ?_ ?_
  · rw [Real.tanh_neg] at hsub
    rw [← hsub]
    congr 1
    ext y
    simp only [Function.comp]
    ring
  · exact (continuous_const.sub (continuous_tanh.pow 2)).continuousOn
  · have himg : Real.tanh '' Set.uIcc (-K) K ⊆ Set.Icc (-Real.tanh K) (Real.tanh K) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact ⟨by rw [← Real.tanh_neg]; exact tanh_le_tanh hy.1, tanh_le_tanh hy.2⟩
    exact (continuousOn_const.sub (continuousOn_id.pow 2)).mul ((hF'.mono himg).pow 2)

/-- **The energy of a stretched profile.** For `K > 0` the function `ψ(y / K)` has derivative
`ψ'(y / K) / K`, and its energy on `[-K, K]` is `1 / K` times the energy of `ψ` on `[-1, 1]`:
`∫_{-K}^{K} (ψ'(y / K) / K)² dy = (1 / K) ∫_{-1}^{1} ψ'(u)² du`. The square gives `K⁻²` and
the substitution `u = y / K` gives `K`. No integrability is needed: both sides use the same
(possibly junk) integral of `ψ'²`. -/
theorem scaled_profile_energy (ψ' : ℝ → ℝ) {K : ℝ} (hK : 0 < K) :
    ∫ y in (-K)..K, (ψ' (y / K) / K) ^ 2 = (1 / K) * ∫ u in (-1 : ℝ)..1, ψ' u ^ 2 := by
  have hfun : (fun y => (ψ' (y / K) / K) ^ 2) = fun y => (1 / K ^ 2) * ψ' (y / K) ^ 2 := by
    ext y; field_simp
  rw [hfun, integral_const_mul, integral_comp_div (fun u => ψ' u ^ 2) hK.ne']
  rw [neg_div, div_self hK.ne', smul_eq_mul]
  field_simp

/-- **The integral left after the conformal factors cancel.** On the catenoid piece the
squared gradient of `f = y / K` is `K⁻² / (a² cosh² y)` and the area element is
`a² cosh² y dy dθ`; their product is `K⁻²` (for `a ≠ 0`; this cancellation is not checked
here). This theorem evaluates `∫_0^{2π} ∫_{-K}^{K} K⁻² dy dθ = 4π / K` for `K > 0`. -/
theorem catenoid_energy (K : ℝ) (hK : 0 < K) :
    ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ _y in (-K)..K, (1 / K) ^ 2 = 4 * Real.pi / K := by
  simp only [integral_const, smul_eq_mul]
  field_simp
  ring

/-- **The ambient lower bound across the gap.** A segment of length `2aY` whose end values are
`±Y / K` carries energy at least `(2Y / K)² / (2aY)` by `dirichlet_interval_lower`, for every
extension differentiable near the segment. For positive
`a`, `Y`, `K` this equals `2Y / (a K²)`. -/
theorem gap_energy_ratio (a Y K : ℝ) (ha : 0 < a) (hY : 0 < Y) (hK : 0 < K) :
    (2 * Y / K) ^ 2 / (2 * a * Y) = 2 * Y / (a * K ^ 2) := by
  field_simp

/-- The Euclidean inner product of two vectors of `ℝ³` written in coordinates. -/
theorem inner_vec3 (x₀ x₁ x₂ y₀ y₁ y₂ : ℝ) :
    inner ℝ (!₂[x₀, x₁, x₂] : EuclideanSpace ℝ (Fin 3)) !₂[y₀, y₁, y₂]
      = x₀ * y₀ + x₁ * y₁ + x₂ * y₂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- **The frame of the catenoid.** For the catenoid `X = a (cosh y cos θ, cosh y sin θ, y)`,
take the vectors `X_y`, `X_θ`, `X_yy`, `X_θθ` and `ν` as written on the page. Then
`|X_y|² = |X_θ|² = a² cosh² y` and `X_y ⊥ X_θ`, so the induced metric is
`a² cosh² y (dy² + dθ²)`; `X_yy + X_θθ = 0`, the page's criterion for minimality (the
inference to `Δ_M X = 0` is not checked); and
`ν = (-cos θ / cosh y, -sin θ / cosh y, tanh y)` is a unit vector orthogonal to `X_y` and `X_θ`.
This checks the algebra of the given vectors; they are not derived as derivatives in Lean. -/
theorem catenoid_frame (a y θ : ℝ) :
    let Xy : EuclideanSpace ℝ (Fin 3) :=
      !₂[a * Real.sinh y * Real.cos θ, a * Real.sinh y * Real.sin θ, a]
    let Xθ : EuclideanSpace ℝ (Fin 3) :=
      !₂[-(a * Real.cosh y * Real.sin θ), a * Real.cosh y * Real.cos θ, 0]
    let Xyy : EuclideanSpace ℝ (Fin 3) :=
      !₂[a * Real.cosh y * Real.cos θ, a * Real.cosh y * Real.sin θ, 0]
    let Xθθ : EuclideanSpace ℝ (Fin 3) :=
      !₂[-(a * Real.cosh y * Real.cos θ), -(a * Real.cosh y * Real.sin θ), 0]
    let ν : EuclideanSpace ℝ (Fin 3) :=
      !₂[-(Real.cos θ / Real.cosh y), -(Real.sin θ / Real.cosh y), Real.tanh y]
    inner ℝ Xy Xy = a ^ 2 * Real.cosh y ^ 2 ∧ inner ℝ Xθ Xθ = a ^ 2 * Real.cosh y ^ 2 ∧
      inner ℝ Xy Xθ = 0 ∧ Xyy + Xθθ = 0 ∧ ‖ν‖ = 1 ∧ inner ℝ ν Xy = 0 ∧ inner ℝ ν Xθ = 0 := by
  intro Xy Xθ Xyy Xθθ ν
  have hc := Real.cosh_pos y
  have hcs := Real.cosh_sq y
  have hsc := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_vec3]
    linear_combination a ^ 2 * Real.sinh y ^ 2 * hsc - a ^ 2 * hcs
  · rw [inner_vec3]
    linear_combination a ^ 2 * Real.cosh y ^ 2 * hsc
  · rw [inner_vec3]
    ring
  · ext i
    fin_cases i <;> simp [Xyy, Xθθ]
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      even_two, Even.neg_pow, Matrix.cons_val_one, Matrix.cons_val, ν]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination hsc - hcs
  · rw [inner_vec3, Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination (-(a * Real.sinh y)) * hsc
  · rw [inner_vec3]
    field_simp
    ring

end RicciFlow.MeanCurvatureFlow.NormalLabelEnergy
