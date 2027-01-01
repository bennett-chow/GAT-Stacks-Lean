/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Coarea for the height function on the unit sphere

Source: the lesson "Coarea on a sphere and a cylinder",
`/geometric-measure-theory/levels.html` (section `#strips`, paragraphs
`#gradient` and `#cap`, figure `#ratio`, fold-outs `#coordinates` and `#square`).

Let `S²` be the unit sphere in `ℝ³ = EuclideanSpace ℝ (Fin 3)`, let `e₃ = (0, 0, 1)` be the
vertical unit vector, and let `f(p) = ⟪e₃, p⟫` be the height. A level `f = u` with
`-1 < u < 1` is a circle of radius `ρ(u) = √(1 - u²)`. This file checks the explicit
calculations of the lesson.

* `heightGradient` (`#gradient`): at a unit vector `p` with height `u = ⟪e₃, p⟫`, the vector
  `g = e₃ - u p` is tangent (`⟪g, p⟫ = 0`), has the same inner product as `e₃` with every
  tangent vector (so it represents the differential of height on the tangent plane), and
  `‖g‖² = 1 - u²`, i.e. `‖g‖ = ρ(u)`.
* `chart_spec` (`#coordinates`): for `-1 < u < 1` the map
  `X(u, θ) = (ρ cos θ, ρ sin θ, u)` lands on the unit sphere at height `u`; its partial
  derivatives are the explicit vectors `X_u = (-u cos θ / ρ, -u sin θ / ρ, 1)` and
  `X_θ = (-ρ sin θ, ρ cos θ, 0)`; these are perpendicular, `|X_u| = 1 / ρ`, `|X_θ| = ρ`, and
  the area Jacobian `|X_u| |X_θ|` equals one.
* `band_area` (`#ratio`, `#coordinates`): the area per unit height `2πρ / ρ = 2π`; for
  `-1 < a < b < 1` the double integral of the Jacobian over `[a, b] × [0, 2π]` equals
  `2π (b - a)`; along the closed bands `[-1 + 1/(n+2), 1 - 1/(n+2)]`, which approach both
  poles, these integrals tend to `4π`. For a cap only one end moves: with `0 < r < 2` and
  `b = -1 + r²/2` fixed, the integral from `-1 + ε` to `b` is `2π(r²/2 - ε)` and tends to
  `π r²`.
* `cap_height` (`#cap`): for a unit vector `p` and the south pole `-e₃`,
  `‖p + e₃‖² = 2 (1 + ⟪e₃, p⟫)`, so `p` lies in the closed ball of radius `r ≥ 0` about the
  south pole exactly when its height above the south pole is at most `r² / 2`, for every
  `r ≥ 0`; and `2π (r² / 2) = π r²`. The cap area is `π r²` only for `0 ≤ r ≤ 2`; for
  `r ≥ 2` the ball contains the whole sphere, of area `4π`.
* `square_levels`, `square_area` (`#square`): the exercise with `f = z²`. On a level
  `z² = s` (`0 < s < 1`) the vector `2 z g` has length `2 √s √(1 - s)`, the two circles at
  heights `±√s` have combined length `4π √(1 - s)`, and the quotient is `2π / √s`; and
  `∫_ε^t 2π / √s ds = 4π (√t - √ε) → 4π √t` as `ε ↓ 0`. The limit formula holds for every
  `t > 0`; the exercise takes `0 < t < 1`, and only for `t ≤ 1` is `4π √t` the area of a band
  of the sphere (at `t = 4` it gives `8π`, while the sphere has area `4π`).
* `strip_coarea` (`#strips`): for `f(x, y) = c x` on the unit square with `c ≥ 1`, the
  rectangle `E = [0, 1/c] × [0, 1]` lies in the square and has area `1 / c`,
  `∫_E c = c · (1/c)`, and `∫_0^1 1 ds = c · (1/c)`.

Not proved here: the general coarea formula, the area formula for the parametrization `X`
(that the surface measure of the band is the integral of the Jacobian), and the
identification of `g` with the Riemannian gradient of the restriction of height to `S²`.
The theorems below check the explicit vectors, norms, integrals and limits that the lesson
feeds into those formulas.
-/

namespace RicciFlow.MeasureTheory.SphereHeightCoarea

open Real Filter Topology
open _root_.MeasureTheory
open scoped InnerProductSpace

/-- The vertical unit vector `e₃ = (0, 0, 1)` of `ℝ³`; the height of `p` is `⟪e₃, p⟫`. -/
noncomputable def e3 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

/-- The radius `ρ(u) = √(1 - u²)` of the circle at height `u` on the unit sphere. -/
noncomputable def rho (u : ℝ) : ℝ := Real.sqrt (1 - u ^ 2)

/-- The height-angle parametrization `X(u, θ) = (ρ(u) cos θ, ρ(u) sin θ, u)` of the unit
sphere away from the poles. -/
noncomputable def chart (u θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[rho u * Real.cos θ, rho u * Real.sin θ, u]

/-- The explicit vector `X_u = (-u cos θ / ρ, -u sin θ / ρ, 1)`, the derivative of the chart
in the height `u` (see `chart_spec`). -/
noncomputable def chartU (u θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-u * Real.cos θ / rho u, -u * Real.sin θ / rho u, 1]

/-- The explicit vector `X_θ = (-ρ sin θ, ρ cos θ, 0)`, the derivative of the chart in the
angle `θ` (see `chart_spec`). -/
noncomputable def chartθ (u θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-rho u * Real.sin θ, rho u * Real.cos θ, 0]

/-- The inner product of two explicit vectors of `ℝ³`. -/
lemma inner_vec3 (a b c a' b' c' : ℝ) :
    ⟪(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)), !₂[a', b', c']⟫_ℝ =
      a * a' + b * b' + c * c' := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  ring

/-- The Euclidean length of an explicit vector of `ℝ³`. -/
lemma norm_vec3 (a b c : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, sq_abs]

/-- The vertical vector has length one. -/
lemma norm_e3 : ‖e3‖ = 1 := by
  simp [e3]

/-- The tangential projection of a vector `e` at a unit vector `p` of a real inner product
space. With `u = ⟪e, p⟫`, the vector `e - u p` is orthogonal to `p`, has the same inner
product as `e` with every vector orthogonal to `p`, and `‖e - u p‖² = ‖e‖² - u²`.
Only `‖p‖ = 1` is used. -/
lemma tangentialProjection {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e p : F) (hp : ‖p‖ = 1) :
    ⟪e - ⟪e, p⟫_ℝ • p, p⟫_ℝ = 0 ∧
      (∀ v : F, ⟪v, p⟫_ℝ = 0 → ⟪e - ⟪e, p⟫_ℝ • p, v⟫_ℝ = ⟪e, v⟫_ℝ) ∧
      ‖e - ⟪e, p⟫_ℝ • p‖ ^ 2 = ‖e‖ ^ 2 - ⟪e, p⟫_ℝ ^ 2 := by
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp]
    ring
  · rw [inner_sub_left, real_inner_smul_left, real_inner_comm v p, hv]
    ring
  · rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, hp]
    ring

/-- **Gradient of height on the unit sphere** (`#gradient`). Let `p` be a unit vector of
`ℝ³` and `u = ⟪e₃, p⟫` its height. The vector `g = e₃ - u p` is tangent to the sphere at
`p`; for every tangent vector `v` (that is, `⟪v, p⟫ = 0`) it satisfies `⟪g, v⟫ = ⟪e₃, v⟫`,
the derivative of height along `v`; and `‖g‖² = 1 - u²`, so `‖g‖ = ρ(u) = √(1 - u²)`.
Only `‖p‖ = 1` and `‖e₃‖ = 1` are used. -/
theorem heightGradient (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ = 1) :
    ⟪e3 - ⟪e3, p⟫_ℝ • p, p⟫_ℝ = 0 ∧
      (∀ v : EuclideanSpace ℝ (Fin 3), ⟪v, p⟫_ℝ = 0 →
        ⟪e3 - ⟪e3, p⟫_ℝ • p, v⟫_ℝ = ⟪e3, v⟫_ℝ) ∧
      ‖e3 - ⟪e3, p⟫_ℝ • p‖ ^ 2 = 1 - ⟪e3, p⟫_ℝ ^ 2 ∧
      ‖e3 - ⟪e3, p⟫_ℝ • p‖ = rho ⟪e3, p⟫_ℝ := by
  obtain ⟨h1, h2, h3⟩ := tangentialProjection e3 p hp
  rw [norm_e3, one_pow] at h3
  refine ⟨h1, h2, h3, ?_⟩
  rw [rho, ← h3, Real.sqrt_sq (norm_nonneg _)]

/-- Positivity of `ρ(u)` strictly between the poles. -/
lemma rho_pos {u : ℝ} (hu : -1 < u) (hu' : u < 1) : 0 < rho u :=
  Real.sqrt_pos.2 (by nlinarith)

/-- `ρ(u)² = 1 - u²` for `-1 < u < 1`. -/
lemma rho_sq {u : ℝ} (hu : -1 < u) (hu' : u < 1) : rho u ^ 2 = 1 - u ^ 2 :=
  Real.sq_sqrt (by nlinarith)

/-- The derivative of `ρ(u) = √(1 - u²)` is `-u / ρ(u)` for `-1 < u < 1`. -/
lemma hasDerivAt_rho {u : ℝ} (hu : -1 < u) (hu' : u < 1) :
    HasDerivAt rho (-u / rho u) u := by
  have h1 : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-((2 : ℕ) * u ^ (2 - 1))) u :=
    (hasDerivAt_pow 2 u).const_sub 1
  have hne : (1 : ℝ) - u ^ 2 ≠ 0 := by nlinarith
  have h2 := h1.sqrt hne
  have hρ : rho u ≠ 0 := (rho_pos hu hu').ne'
  have hs : Real.sqrt (1 - u ^ 2) ≠ 0 := hρ
  have h3 : HasDerivAt rho (-((2 : ℕ) * u ^ (2 - 1)) / (2 * Real.sqrt (1 - u ^ 2))) u := h2
  convert h3 using 1
  rw [div_eq_div_iff hρ (mul_ne_zero two_ne_zero hs), rho]
  push_cast
  ring

/-- A curve in `ℝ³` given by three real components is differentiable with the componentwise
derivative. -/
lemma hasDerivAt_vec3 {f g h : ℝ → ℝ} {f' g' h' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun t => (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3)))
      (!₂[f', g', h'] : EuclideanSpace ℝ (Fin 3)) x := by
  have hpi : HasDerivAt (fun t => (![f t, g t, h t] : Fin 3 → ℝ)) ![f', g', h'] x := by
    refine hasDerivAt_pi.2 (fun i => ?_)
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    x hpi

/-- **The height-angle chart** (`#coordinates`). For `-1 < u < 1` and any angle `θ`, the
chart `X(u, θ) = (ρ cos θ, ρ sin θ, u)` has partial derivatives `X_u = chartU u θ` and
`X_θ = chartθ u θ`; these are perpendicular, `‖X_u‖ = 1 / ρ`, `‖X_θ‖ = ρ`, so the area
Jacobian `‖X_u‖ ‖X_θ‖` is one; and `X(u, θ)` is a unit vector of height `u`. The bounds
`-1 < u < 1` give `ρ > 0`, needed for `X_u` and for the derivative of `ρ`. -/
theorem chart_spec (u θ : ℝ) (hu : -1 < u) (hu' : u < 1) :
    HasDerivAt (fun v => chart v θ) (chartU u θ) u ∧
      HasDerivAt (fun φ => chart u φ) (chartθ u θ) θ ∧
      ⟪chartU u θ, chartθ u θ⟫_ℝ = 0 ∧
      ‖chartU u θ‖ = 1 / rho u ∧ ‖chartθ u θ‖ = rho u ∧
      ‖chartU u θ‖ * ‖chartθ u θ‖ = 1 ∧
      ‖chart u θ‖ = 1 ∧ ⟪e3, chart u θ⟫_ℝ = u := by
  have hpos := rho_pos hu hu'
  have hne := hpos.ne'
  have hsq := rho_sq hu hu'
  have hsc := Real.cos_sq_add_sin_sq θ
  have hρk : rho u * (1 / rho u) = 1 := mul_one_div_cancel hne
  have hU : ‖chartU u θ‖ = 1 / rho u := by
    rw [chartU, norm_vec3]
    have : (-u * Real.cos θ / rho u) ^ 2 + (-u * Real.sin θ / rho u) ^ 2 + 1 ^ 2 =
        (1 / rho u) ^ 2 := by
      linear_combination (u ^ 2 * (1 / rho u) ^ 2) * hsc + (1 / rho u) ^ 2 * hsq -
        (rho u * (1 / rho u) + 1) * hρk
    rw [this, Real.sqrt_sq (by positivity)]
  have hT : ‖chartθ u θ‖ = rho u := by
    rw [chartθ, norm_vec3]
    have : (-rho u * Real.sin θ) ^ 2 + (rho u * Real.cos θ) ^ 2 + 0 ^ 2 = rho u ^ 2 := by
      linear_combination rho u ^ 2 * hsc
    rw [this, Real.sqrt_sq hpos.le]
  refine ⟨?_, ?_, ?_, hU, hT, ?_, ?_, ?_⟩
  · have hρ := hasDerivAt_rho hu hu'
    refine hasDerivAt_vec3 ?_ ?_ (hasDerivAt_id' u)
    · convert hρ.mul_const (Real.cos θ) using 1
      ring
    · convert hρ.mul_const (Real.sin θ) using 1
      ring
  · refine hasDerivAt_vec3 ?_ ((Real.hasDerivAt_sin θ).const_mul (rho u))
      (hasDerivAt_const θ u)
    convert (Real.hasDerivAt_cos θ).const_mul (rho u) using 1
    ring
  · rw [chartU, chartθ, inner_vec3]
    field_simp
    ring
  · rw [hU, hT, one_div_mul_cancel hne]
  · rw [chart, norm_vec3]
    have : (rho u * Real.cos θ) ^ 2 + (rho u * Real.sin θ) ^ 2 + u ^ 2 = 1 := by
      linear_combination rho u ^ 2 * hsc + hsq
    rw [this, Real.sqrt_one]
  · simp [e3, chart, EuclideanSpace.inner_single_left]

/-- The inner angle integral: for `-1 < u < 1`, `∫_0^{2π} ‖X_u‖ ‖X_θ‖ dθ = 2π`. -/
lemma angle_integral {u : ℝ} (hu : -1 < u) (hu' : u < 1) :
    (∫ θ in (0 : ℝ)..2 * π, ‖chartU u θ‖ * ‖chartθ u θ‖) = 2 * π := by
  have h : ∀ θ, ‖chartU u θ‖ * ‖chartθ u θ‖ = 1 := fun θ =>
    (chart_spec u θ hu hu').2.2.2.2.2.1
  simp only [h, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]

/-- The band integral: for `-1 < a ≤ b < 1`,
`∫_a^b ∫_0^{2π} ‖X_u‖ ‖X_θ‖ dθ du = 2π (b - a)`. -/
lemma band_integral {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    (∫ u in a..b, ∫ θ in (0 : ℝ)..2 * π, ‖chartU u θ‖ * ‖chartθ u θ‖) =
      2 * π * (b - a) := by
  rw [intervalIntegral.integral_congr (g := fun _ => 2 * π) ?_]
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  · intro u hu
    rw [Set.uIcc_of_le hab] at hu
    exact angle_integral (by linarith [hu.1]) (by linarith [hu.2])

/-- **Area per unit height and band area** (`#ratio`, `#coordinates`). For `-1 < u < 1`
the circle length `2πρ(u)` divided by the gradient length `ρ(u)` is `2π`. For
`-1 < a < b < 1` the integral of the area Jacobian `‖X_u‖ ‖X_θ‖` over
`[a, b] × [0, 2π]` is `2π (b - a)`. Over the closed bands
`[-1 + 1/(n+2), 1 - 1/(n+2)]`, which stay away from the poles where `ρ = 0`, these
integrals tend to `4π`; this limit approaches both poles. For a cap about the south pole one
fixes `b = -1 + r²/2` (`0 < r < 2`) and lets only `a = -1 + ε` tend to `-1`; the integrals
`2π(r²/2 - ε)` tend to `π r²`. That the integrals are surface areas is the area formula (with
`0 ≤ θ < 2π` for injectivity, the repeated meridian and the poles having measure zero), not
proved here. -/
theorem band_area (a b : ℝ) (ha : -1 < a) (hab : a < b) (hb : b < 1) :
    (∀ u : ℝ, -1 < u → u < 1 → 2 * π * rho u / rho u = 2 * π) ∧
      (∫ u in a..b, ∫ θ in (0 : ℝ)..2 * π, ‖chartU u θ‖ * ‖chartθ u θ‖) = 2 * π * (b - a) ∧
      Tendsto (fun n : ℕ => ∫ u in (-1 + 1 / ((n : ℝ) + 2))..(1 - 1 / ((n : ℝ) + 2)),
        ∫ θ in (0 : ℝ)..2 * π, ‖chartU u θ‖ * ‖chartθ u θ‖) atTop (𝓝 (4 * π)) := by
  refine ⟨fun u hu hu' => mul_div_cancel_right₀ _ (rho_pos hu hu').ne',
    band_integral ha hab.le hb, ?_⟩
  have hδ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      (fun n => ?_)
    simp only [Function.comp_apply]
    push_cast
    ring
  have hlim : Tendsto (fun n : ℕ => 2 * π * ((1 - 1 / ((n : ℝ) + 2)) - (-1 + 1 / ((n : ℝ) + 2))))
      atTop (𝓝 (2 * π * ((1 - 0) - (-1 + 0)))) :=
    ((tendsto_const_nhds.sub hδ).sub (tendsto_const_nhds.add hδ)).const_mul _
  rw [show 2 * π * ((1 - 0) - (-1 + 0)) = 4 * π by ring] at hlim
  refine hlim.congr (fun n => ?_)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hδpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hδle : 1 / ((n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  rw [band_integral (by linarith) (by linarith) (by linarith)]

/-- **Caps about the south pole** (`#cap`). For a unit vector `p` of `ℝ³`,
`‖p - (-e₃)‖² = 2 (1 + ⟪e₃, p⟫)`. Hence for `r ≥ 0`, `p` lies in the closed ball of radius
`r` about the south pole `-e₃` exactly when its height above the south pole,
`⟪e₃, p⟫ + 1`, is at most `r² / 2`. Finally `2π (r² / 2) = π r²`: this is the arithmetic
behind the page's claim that a cap of height `r² / 2` has area `π r²` by the band formula
`2π h`, valid for `0 ≤ r ≤ 2`; for `r ≥ 2` the closed ball contains the whole sphere, whose
area is `4π`. The cap's area itself is not proved here (the band formula reaching the pole
would be the one-sided limit `a ↓ -1` with `b = -1 + r²/2` fixed). -/
theorem cap_height (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 ≤ r) :
    ‖p - -e3‖ ^ 2 = 2 * (1 + ⟪e3, p⟫_ℝ) ∧
      (‖p - -e3‖ ≤ r ↔ ⟪e3, p⟫_ℝ + 1 ≤ r ^ 2 / 2) ∧
      2 * π * (r ^ 2 / 2) = π * r ^ 2 := by
  have h1 : ‖p - -e3‖ ^ 2 = 2 * (1 + ⟪e3, p⟫_ℝ) := by
    rw [sub_neg_eq_add, norm_add_sq_real, hp, norm_e3, real_inner_comm e3 p]
    ring
  refine ⟨h1, ?_, by ring⟩
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero, h1]
  constructor <;> intro h <;> linarith

/-- **The level circles of `z²`** (`#square`). Let `0 < s < 1`. At a unit vector `p` with
`⟪e₃, p⟫² = s`, the vector `2 ⟪e₃, p⟫ g`, with `g = e₃ - ⟪e₃, p⟫ p` the height gradient of
`heightGradient`, has length `2 √s √(1 - s)`. The circles at heights `±√s` both have radius
`√(1 - s)`, combined length `4π √(1 - s)`, and dividing by `2 √s √(1 - s)` gives `2π / √s`.
That `2 z g` is the tangential gradient of `z²` (the chain rule on the sphere) is not proved
here. -/
theorem square_levels (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    (∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 → ⟪e3, p⟫_ℝ ^ 2 = s →
        ‖(2 * ⟪e3, p⟫_ℝ) • (e3 - ⟪e3, p⟫_ℝ • p)‖ = 2 * Real.sqrt s * Real.sqrt (1 - s)) ∧
      rho (Real.sqrt s) = Real.sqrt (1 - s) ∧ rho (-Real.sqrt s) = Real.sqrt (1 - s) ∧
      2 * π * rho (Real.sqrt s) + 2 * π * rho (-Real.sqrt s) = 4 * π * Real.sqrt (1 - s) ∧
      4 * π * Real.sqrt (1 - s) / (2 * Real.sqrt s * Real.sqrt (1 - s)) =
        2 * π / Real.sqrt s := by
  have hplus : rho (Real.sqrt s) = Real.sqrt (1 - s) := by
    rw [rho, Real.sq_sqrt hs.le]
  have hminus : rho (-Real.sqrt s) = Real.sqrt (1 - s) := by
    rw [rho, neg_sq, Real.sq_sqrt hs.le]
  have h1 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h2 : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.2 (by linarith)
  refine ⟨fun p hp hu => ?_, hplus, hminus, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two, (heightGradient p hp).2.2.2, rho,
      ← Real.sqrt_sq_eq_abs, hu]
  · rw [hplus, hminus]
    ring
  · rw [div_eq_div_iff (by positivity) h1.ne']
    ring

/-- The antiderivative step of `#square`: for `0 < ε ≤ t`,
`∫_ε^t 2π / √s ds = 4π (√t - √ε)`. -/
lemma integral_two_pi_div_sqrt {ε t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) :
    (∫ s in ε..t, 2 * π / Real.sqrt s) = 4 * π * (Real.sqrt t - Real.sqrt ε) := by
  have hpos : ∀ x ∈ Set.uIcc ε t, 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le hεt] at hx
    exact hε.trans_le hx.1
  have hderiv : ∀ x ∈ Set.uIcc ε t,
      HasDerivAt (fun s => 4 * π * Real.sqrt s) (2 * π / Real.sqrt x) x := by
    intro x hx
    have hx0 := hpos x hx
    have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx0).ne'
    convert (Real.hasDerivAt_sqrt hx0.ne').const_mul (4 * π) using 1
    rw [mul_one_div, div_eq_div_iff hsx (mul_ne_zero two_ne_zero hsx)]
    ring
  have hcont : ContinuousOn (fun s => 2 * π / Real.sqrt s) (Set.uIcc ε t) :=
    continuousOn_const.div Real.continuous_sqrt.continuousOn
      (fun x hx => (Real.sqrt_pos.2 (hpos x hx)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

/-- **Area between the levels `z² = 0` and `z² = t`** (`#square`). For `t > 0` and
`0 < ε ≤ t`, `∫_ε^t 2π / √s ds = 4π (√t - √ε)`; as `ε ↓ 0` these integrals tend to
`4π √t`; and `4π √t = 2π (√t - (-√t))`, the area per unit height `2π` times the height
`2 √t` of the band `-√t ≤ z ≤ √t`. The integrand is unbounded at `s = 0`, which is why the
integral is taken from `ε > 0`. The formulas hold for every `t > 0`; the exercise takes
`0 < t < 1`, and the band reading needs `t ≤ 1` (at `t = 4` the value `8π` exceeds the area
`4π` of the sphere). -/
theorem square_area (t : ℝ) (ht : 0 < t) :
    (∀ ε : ℝ, 0 < ε → ε ≤ t →
        (∫ s in ε..t, 2 * π / Real.sqrt s) = 4 * π * (Real.sqrt t - Real.sqrt ε)) ∧
      Tendsto (fun ε : ℝ => ∫ s in ε..t, 2 * π / Real.sqrt s) (𝓝[>] 0)
        (𝓝 (4 * π * Real.sqrt t)) ∧
      4 * π * Real.sqrt t = 2 * π * (Real.sqrt t - -Real.sqrt t) := by
  refine ⟨fun ε hε hεt => integral_two_pi_div_sqrt hε hεt, ?_, by ring⟩
  have h0 : Tendsto (fun ε : ℝ => 4 * π * (Real.sqrt t - Real.sqrt ε)) (𝓝[>] 0)
      (𝓝 (4 * π * (Real.sqrt t - Real.sqrt 0))) :=
    ((continuous_const.mul (continuous_const.sub Real.continuous_sqrt)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [Real.sqrt_zero, sub_zero] at h0
  refine h0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
  rw [integral_two_pi_div_sqrt hε.1 hε.2.le]

/-- **The linear model** (`#strips`). For `f(x, y) = c x` on the unit square `Q = [0, 1]²`
with `c ≥ 1`, the rectangle `E = [0, 1/c] × [0, 1]` filled by the fibers `f = s`,
`0 ≤ s ≤ 1`, lies in `Q` (this uses `c ≥ 1`) and has area `1 / c`. The integral of
`|∇f| = c` over `E` is `c · (1/c)`, and so is the integral over `0 ≤ s ≤ 1` of the fiber
length one. -/
theorem strip_coarea (c : ℝ) (hc : 1 ≤ c) :
    Set.Icc (0 : ℝ) (1 / c) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      volume (Set.Icc (0 : ℝ) (1 / c) ×ˢ Set.Icc (0 : ℝ) 1) = ENNReal.ofReal (1 / c) ∧
      (∫ _q in Set.Icc (0 : ℝ) (1 / c) ×ˢ Set.Icc (0 : ℝ) 1, c) = c * (1 / c) ∧
      (∫ _s in (0 : ℝ)..1, (1 : ℝ)) = c * (1 / c) := by
  have hc0 : 0 < c := by linarith
  have hle : 1 / c ≤ 1 := by
    rw [div_le_one hc0]
    exact hc
  have hvol : volume (Set.Icc (0 : ℝ) (1 / c) ×ˢ Set.Icc (0 : ℝ) 1) =
      ENNReal.ofReal (1 / c) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    simp
  refine ⟨Set.prod_mono (Set.Icc_subset_Icc le_rfl hle) subset_rfl, hvol, ?_, ?_⟩
  · rw [setIntegral_const, measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, mul_comm]
  · rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div_cancel hc0.ne']
    norm_num

end RicciFlow.MeasureTheory.SphereHeightCoarea
