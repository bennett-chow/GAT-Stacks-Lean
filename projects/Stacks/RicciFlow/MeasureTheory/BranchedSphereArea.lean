/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Data.Matrix.Mul

/-! # The branched model sphere `z ↦ z^d`: area, curvature and flux

Source: `geometric-measure-theory/sphere-branches.html` ("Branch points and the area of a
harmonic sphere", Chapter 14 §4), the `#read` fold-out inside the `#question` section, the
`#curvature` section with its `#conformal` fold-out and `#branch-sum` boxed item, the
`#infinite` fold-out inside the `#zeros` section, and the `#hopf` and `#trace` sections.

In the stereographic chart `z` of the unit sphere the round metric is
`(2 / (1 + |z|²))² |dz|²`. Pulling it back by the power map `z ↦ z^d` (`d ≥ 1`) gives the
conformal metric `ρ_d(r)² |dz|²`, with `r = |z|` and
`ρ_d(r) = 2 d r^(d-1) / (1 + r^(2d))`. This file proves the following facts about this model.

* `power_map_chart`: `(z^d)' = d z^(d-1)` with `d ≠ 0`, so the derivative vanishes to order
  `d - 1` at `0`; in the inverted charts `1 / (1/w)^d = w^d`, so the same holds at infinity;
  and the curvature count `4πd = 4π + 2π((d - 1) + (d - 1))`.
* `hasDerivAt_logFactor`, `hasDerivAt_logFactorDeriv`, `radial_curvature_one`: with
  `W = log ρ_d`, for `r > 0` the explicit first and second derivatives, and
  `W'' + W'/r = -ρ_d²`. For a radial function `W'' + W'/r` is the Euclidean Laplacian, and
  `K = -e^(-2W) ΔW` is the Gaussian curvature of `e^(2W)|dz|²` (the `#conformal` formula,
  not proved here). So the pulled-back metric has curvature one off the poles.
* `hasDerivAt_area_primitive`, `integral_area`: the radial area integral
  `∫₀^∞ 2π r ρ_d(r)² dr = 4πd`, from the primitive `-4πd / (1 + r^(2d))`. The reduction of the
  area `∫ ρ_d² dx dy` to this radial integral (polar coordinates) is not proved here.
* `flux_identity`, `tendsto_flux`: with `v = log ρ_1` (the round factor), `r W'` and `r v'` in
  closed form, and `r (W - v)' → d - 1` as `r → 0⁺`; hence the circle flux, taken radially
  outward from the center, `2π r (W - v)' → 2π(d - 1)`. On the punctured sphere the conormal
  points toward the center, so that flux is `-2π r (W - v)' → -2π(d - 1)`, and subtracting it
  gives the positive curvature contribution; for `d = 1` both poles are regular. The page reads
  this as the branch contribution of a zero of order `d - 1` (that reading is not proved here).
* `cauchy_absorption`: the Cauchy kernel constant `(1/π) ∫₀^{2r} 2π = 4r`, the absorption step
  `G ≤ 4r(AG + K)`, `4rA ≤ 1/2`, `G ≥ 0` give `G ≤ 8rK`, and `(2ρ/r)^k → 0` for `0 ≤ ρ < r/2`.
* `hopf_square`, `hopf_chart_change`: for `a, b ∈ ℝⁿ`, `4 Σ ((a - ib)/2)² =
  |a|² - |b|² - 2i⟨a,b⟩`, which vanishes exactly when `|a| = |b|` and `⟨a,b⟩ = 0`; and
  `Σ (-z⁻² x_i)² = z⁻⁴ Σ x_i²` (the chart change `u_z = -z⁻² u_w`).
* `trace_identities`: for an orthonormal frame `e₁, e₂, e₃` with sectional curvatures `s₁₂`,
  `s₁₃`, `s₂₃`, `Ric(e₁,e₁) + Ric(e₂,e₂) = R/2 + s₁₂` with `R = 2(s₁₂ + s₁₃ + s₂₃)`; and for
  principal curvatures `κ, -κ`, `κ(-κ) = -|II|²/2` with `|II|² = κ² + κ²`.

The page's theorem `V_u(Φ) ≤ -4π - 2πB - ½ R_min A_g(u)` for a general harmonic sphere is not
proved here; this file checks its explicit model and its scalar steps. The disk case is the
subject of the least-area-disks branch-turning lessons and of Ziyang Qin's
`DifferentialGeometry` (Geometry/MinimalSurface/Plateau), which are not restated.
-/

namespace RicciFlow.MeasureTheory.BranchedSphereArea

open _root_.MeasureTheory Real Filter Topology

/-- The conformal factor `ρ_d(r) = 2 d r^(d-1) / (1 + r^(2d))` of the round metric pulled back by
`z ↦ z^d` in the stereographic chart, at radius `r = |z|`; the metric is `ρ_d(r)² |dz|²`.
For `d = 1` it is the round factor `2 / (1 + r²)` (`factor_one`). -/
noncomputable def factor (d : ℕ) (r : ℝ) : ℝ := 2 * d * r ^ (d - 1) / (1 + r ^ (2 * d))

/-- The logarithm `W = log ρ_d` of the conformal factor, so the metric is `e^(2W) |dz|²`.
It is meaningful for `r > 0` (and `d ≥ 1`), where `ρ_d > 0`. -/
noncomputable def logFactor (d : ℕ) (r : ℝ) : ℝ := Real.log (factor d r)

/-- The radial derivative `W'(r) = (d - 1)/r - 2 d r^(2d-1) / (1 + r^(2d))` of `W = log ρ_d`
(see `hasDerivAt_logFactor`; valid for `d ≥ 1`, `r > 0`). -/
noncomputable def logFactorDeriv (d : ℕ) (r : ℝ) : ℝ :=
  ((d : ℝ) - 1) / r - 2 * d * r ^ (2 * d - 1) / (1 + r ^ (2 * d))

/-- The second radial derivative
`W''(r) = -(d - 1)/r² - (2d(2d - 1) r^(2d-2) - 2d r^(4d-2)) / (1 + r^(2d))²`
(see `hasDerivAt_logFactorDeriv`; valid for `d ≥ 1`, `r > 0`). -/
noncomputable def logFactorDeriv2 (d : ℕ) (r : ℝ) : ℝ :=
  -((d : ℝ) - 1) / r ^ 2
    - (2 * d * (2 * (d : ℝ) - 1) * r ^ (2 * d - 2) - 2 * d * r ^ (4 * d - 2))
      / (1 + r ^ (2 * d)) ^ 2

/-- `1 + s^(2m)` is positive: the power is even. -/
private lemma one_add_pow_pos (s : ℝ) (m : ℕ) : 0 < 1 + s ^ (2 * m) := by
  have : 0 ≤ s ^ (2 * m) := by
    rw [pow_mul]
    positivity
  linarith

/-- The power map in both charts (`#read`). For `d ≥ 1`: the complex derivative of `z ↦ z^d` is
`d z^(d-1)` with `d ≠ 0` (so, as the page says, the differential vanishes at `0` to order
`d - 1`; the order of vanishing itself is not formalized); in the inverted coordinates
`w = 1/z` on source and target the map reads `1 / (1/w)^d = w^d`, the same map; and the real
identity `4πd = 4π + 2π((d - 1) + (d - 1))`, which the page reads as the area `4πd` of a
curvature-one metric equal to the round `4π` plus `2π` times the two branch orders (that
reading is not proved here). The hypothesis `1 ≤ d` is used only for `d ≠ 0`. -/
theorem power_map_chart (d : ℕ) (hd : 1 ≤ d) :
    (∀ z : ℂ, HasDerivAt (fun z : ℂ => z ^ d) ((d : ℂ) * z ^ (d - 1)) z) ∧ (d : ℂ) ≠ 0 ∧
      (∀ w : ℂ, 1 / (1 / w) ^ d = w ^ d) ∧
      4 * π * d = 4 * π + 2 * π * (((d : ℝ) - 1) + ((d : ℝ) - 1)) := by
  refine ⟨fun z => hasDerivAt_pow d z, Nat.cast_ne_zero.mpr (by omega), fun w => ?_, by ring⟩
  simp [one_div, inv_pow]

/-- For `d = 1` the factor is the round conformal factor `2 / (1 + r²)`. -/
theorem factor_one (r : ℝ) : factor 1 r = 2 / (1 + r ^ 2) := by
  norm_num [factor]

/-- For `d ≥ 1` and `r > 0`, `W = log ρ_d` has derivative `logFactorDeriv d r`
`= (d - 1)/r - 2 d r^(2d-1) / (1 + r^(2d))`. The hypothesis `r > 0` makes `ρ_d(r) > 0`, so that
`W = log(2d) + (d - 1) log r - log(1 + r^(2d))` near `r`. -/
theorem hasDerivAt_logFactor (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (logFactor d) (logFactorDeriv d r) r := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have e0 : 2 * (n + 1) = 2 * n + 2 := by ring
  have e1 : 2 * n + 2 - 1 = 2 * n + 1 := by omega
  have hpos : ∀ s : ℝ, 0 < 1 + s ^ (2 * n + 2) := fun s => by
    rw [← e0]; exact one_add_pow_pos s (n + 1)
  have key : ∀ s : ℝ, 0 < s → logFactor (n + 1) s
      = Real.log (2 * ((n : ℝ) + 1)) + n * Real.log s - Real.log (1 + s ^ (2 * n + 2)) := by
    intro s hs
    have h1 : (2 * ((n : ℝ) + 1) * s ^ n) ≠ 0 := by positivity
    rw [logFactor, factor, Nat.add_sub_cancel, e0]
    push_cast
    rw [Real.log_div h1 (hpos s).ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
  have hD : HasDerivAt
      (fun s => Real.log (2 * ((n : ℝ) + 1)) + n * Real.log s - Real.log (1 + s ^ (2 * n + 2)))
      (n * r⁻¹ - ((((2 * n + 2 : ℕ) : ℝ) * r ^ (2 * n + 2 - 1))) / (1 + r ^ (2 * n + 2))) r := by
    have h1 := (Real.hasDerivAt_log hr.ne').const_mul (n : ℝ)
    have h2 := ((hasDerivAt_pow (2 * n + 2) r).const_add 1).log (hpos r).ne'
    exact (h1.const_add _).sub h2
  refine (hD.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hr] with s hs using key s hs
  · rw [logFactorDeriv, e0, e1]
    push_cast
    field_simp
    ring

/-- For `d ≥ 1` and `r > 0`, the function `logFactorDeriv d` (the first derivative `W'`) has
derivative `logFactorDeriv2 d r` at `r`, so `logFactorDeriv2` is the second derivative `W''`.
The hypothesis `r > 0` is used to differentiate `(d - 1)/r`. -/
theorem hasDerivAt_logFactorDeriv (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (logFactorDeriv d) (logFactorDeriv2 d r) r := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have e0 : 2 * (n + 1) = 2 * n + 2 := by ring
  have e1 : 2 * n + 2 - 1 = 2 * n + 1 := by omega
  have e2 : 2 * n + 2 - 2 = 2 * n := by omega
  have e3 : 4 * (n + 1) - 2 = 4 * n + 2 := by omega
  have e4 : 2 * n + 1 - 1 = 2 * n := by omega
  have hpos : ∀ s : ℝ, 0 < 1 + s ^ (2 * n + 2) := fun s => by
    rw [← e0]; exact one_add_pow_pos s (n + 1)
  have hfun : logFactorDeriv (n + 1) = fun s =>
      (n : ℝ) / s - 2 * ((n : ℝ) + 1) * s ^ (2 * n + 1) / (1 + s ^ (2 * n + 2)) := by
    funext s
    rw [logFactorDeriv, e0, e1]
    push_cast
    ring
  have h1 := (hasDerivAt_const r (n : ℝ)).div (hasDerivAt_id r) hr.ne'
  have h2 := ((hasDerivAt_pow (2 * n + 1) r).const_mul (2 * ((n : ℝ) + 1))).div
    ((hasDerivAt_pow (2 * n + 2) r).const_add 1) (hpos r).ne'
  rw [hfun]
  refine (h1.sub h2).congr_deriv ?_
  rw [logFactorDeriv2, e0, e2, e3, e1, e4]
  simp only [id]
  push_cast
  field_simp
  ring

/-- Curvature one off the poles (`#conformal`). For `d ≥ 1` and `r > 0`,
`W'' + W'/r = -ρ_d²`, where `W'' + W'/r` is the Euclidean Laplacian of the radial function
`W = log ρ_d`; equivalently `-(W'' + W'/r) / e^(2W) = 1`, which is the Gaussian curvature of
`e^(2W)|dz|²` by the page's formula `K dA = -(w_xx + w_yy) dx dy` (that formula is not proved
here). For `d = 1` this is the round metric. The hypothesis `r > 0` makes `ρ_d(r) > 0`. -/
theorem radial_curvature_one (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 0 < r) :
    logFactorDeriv2 d r + logFactorDeriv d r / r = -factor d r ^ 2 ∧
      -(logFactorDeriv2 d r + logFactorDeriv d r / r) / Real.exp (2 * logFactor d r) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have e0 : 2 * (n + 1) = 2 * n + 2 := by ring
  have e1 : 2 * n + 2 - 1 = 2 * n + 1 := by omega
  have e2 : 2 * n + 2 - 2 = 2 * n := by omega
  have e3 : 4 * (n + 1) - 2 = 4 * n + 2 := by omega
  have hpos : 0 < 1 + r ^ (2 * n + 2) := by rw [← e0]; exact one_add_pow_pos r (n + 1)
  have hmain : logFactorDeriv2 (n + 1) r + logFactorDeriv (n + 1) r / r
      = -factor (n + 1) r ^ 2 := by
    rw [logFactorDeriv2, logFactorDeriv, factor, e0, e1, e2, e3, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have hf : 0 < factor (n + 1) r := by
    rw [factor]
    exact div_pos (by positivity) (one_add_pow_pos r (n + 1))
  refine ⟨hmain, ?_⟩
  rw [hmain, logFactor, ← Real.log_rpow hf, Real.exp_log (Real.rpow_pos_of_pos hf 2)]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- For `d ≥ 1` and every real `r`, the function `-4πd / (1 + s^(2d))` has derivative
`2π r ρ_d(r)²` at `r`: both equal `8πd² r^(2d-1) / (1 + r^(2d))²`. This is the primitive of the
radial area density. -/
theorem hasDerivAt_area_primitive (d : ℕ) (hd : 1 ≤ d) (r : ℝ) :
    HasDerivAt (fun s : ℝ => -4 * π * d / (1 + s ^ (2 * d)))
      (2 * π * r * factor d r ^ 2) r := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have e0 : 2 * (n + 1) = 2 * n + 2 := by ring
  have e1 : 2 * n + 2 - 1 = 2 * n + 1 := by omega
  have hpos : 0 < 1 + r ^ (2 * n + 2) := by rw [← e0]; exact one_add_pow_pos r (n + 1)
  rw [e0]
  refine ((hasDerivAt_const r (-4 * π * ((n + 1 : ℕ) : ℝ))).div
    ((hasDerivAt_pow (2 * n + 2) r).const_add 1) hpos.ne').congr_deriv ?_
  rw [factor, e0, e1, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- The area of the degree-`d` sphere (`#read`: "Its area is 4πd"). For `d ≥ 1`,
`∫₀^∞ 2π r ρ_d(r)² dr = 4πd`, as an integral over `Set.Ioi 0`. The integrand is nonnegative,
so integrability comes for free from the primitive `-4πd / (1 + r^(2d))`, which tends to `0` at
infinity and equals `-4πd` at `0` (here `1 ≤ d` gives `0^(2d) = 0`). -/
theorem integral_area (d : ℕ) (hd : 1 ≤ d) :
    (∫ r in Set.Ioi (0 : ℝ), 2 * π * r * factor d r ^ 2) = 4 * π * d := by
  have h2d : 2 * d ≠ 0 := by omega
  have hlim : Tendsto (fun s : ℝ => -4 * π * d / (1 + s ^ (2 * d))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop h2d))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hasDerivAt_area_primitive d hd x)
    (fun x hx => by have : (0 : ℝ) < x := hx; positivity) hlim]
  simp [zero_pow h2d]

/-- The logarithmic flux (`#curvature`, `#branch-sum`). For `d ≥ 1` and `r > 0`:
`r W'(r) = (d - 1) - 2d r^(2d) / (1 + r^(2d))`, and for the round factor (`d = 1`)
`r v'(r) = -2r² / (1 + r²)`. -/
theorem flux_identity (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 0 < r) :
    r * logFactorDeriv d r = ((d : ℝ) - 1) - 2 * d * r ^ (2 * d) / (1 + r ^ (2 * d)) ∧
      r * logFactorDeriv 1 r = -2 * r ^ 2 / (1 + r ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have e0 : 2 * (n + 1) = 2 * n + 2 := by ring
  have e1 : 2 * n + 2 - 1 = 2 * n + 1 := by omega
  have hpos : 0 < 1 + r ^ (2 * n + 2) := by rw [← e0]; exact one_add_pow_pos r (n + 1)
  constructor
  · rw [logFactorDeriv, e0, e1]
    field_simp
    ring
  · norm_num [logFactorDeriv]
    field_simp

/-- The branch order as a limit of fluxes. For `d ≥ 1`, with `W = log ρ_d` and `v = log ρ_1`
(round), `r (W - v)'(r) → d - 1` as `r → 0⁺` (on the page, the singular part of `f = W - v` is
`(d - 1) log r`; that is not proved here), and the circle flux `2π r (W - v)'` tends to
`2π(d - 1)`. The limit is taken through `r > 0` only, where the closed forms of `flux_identity`
hold. -/
theorem tendsto_flux (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun r => r * (logFactorDeriv d r - logFactorDeriv 1 r)) (𝓝[>] 0)
        (𝓝 ((d : ℝ) - 1)) ∧
      Tendsto (fun r => 2 * π * (r * (logFactorDeriv d r - logFactorDeriv 1 r))) (𝓝[>] 0)
        (𝓝 (2 * π * ((d : ℝ) - 1))) := by
  have h2d : 2 * d ≠ 0 := by omega
  set h : ℝ → ℝ := fun r =>
    (((d : ℝ) - 1) - 2 * d * r ^ (2 * d) / (1 + r ^ (2 * d))) - (-2 * r ^ 2 / (1 + r ^ 2))
    with hh
  have hc : Continuous h := by
    refine (continuous_const.sub ((continuous_const.mul (continuous_pow _)).div
      (continuous_const.add (continuous_pow _)) fun x => ?_)).sub
      ((continuous_const.mul (continuous_pow _)).div
        (continuous_const.add (continuous_pow _)) fun x => ?_)
    · exact (one_add_pow_pos x d).ne'
    · have : 0 < 1 + x ^ 2 := by positivity
      exact this.ne'
  have h0 : h 0 = (d : ℝ) - 1 := by simp [hh, zero_pow h2d]
  have hlim : Tendsto h (𝓝[>] 0) (𝓝 ((d : ℝ) - 1)) := by
    rw [← h0]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  have heq : h =ᶠ[𝓝[>] 0] fun r => r * (logFactorDeriv d r - logFactorDeriv 1 r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (0 : ℝ) < r := hr
    obtain ⟨h1, h2⟩ := flux_identity d hd r hr'
    rw [mul_sub, h1, h2]
  have h1 := hlim.congr' heq
  exact ⟨h1, h1.const_mul (2 * π)⟩

/-- Constants of the infinite-order argument (`#infinite`). (i) The Cauchy kernel bound: the
integral of `1/(π|w - z|)` over the disk of radius `2r` about `z` (`r > 0`, ordinary area), in
polar coordinates about `z`, is `(1/π) ∫₀^{2r} 2π dρ = 4r`; the factor `1/π` comes from the Cauchy
formula, and without it the integral is `4πr` (the polar reduction is not proved here).
(ii) Absorption: if `G ≥ 0`, `4rA ≤ 1/2` and `G ≤ 4r(AG + K)`, then `G ≤ 8rK`; here `G ≥ 0` is
what makes `4rA·G ≤ G/2`. (iii) Decay: if `0 ≤ ρ < r/2` then `(2ρ/r)^k → 0` as `k → ∞`. -/
theorem cauchy_absorption :
    (∀ r : ℝ, 1 / π * (∫ _ in (0 : ℝ)..2 * r, 2 * π) = 4 * r) ∧
      (∀ r A G K : ℝ, 0 ≤ G → 4 * r * A ≤ 1 / 2 → G ≤ 4 * r * (A * G + K) → G ≤ 8 * r * K) ∧
      (∀ r ρ : ℝ, 0 ≤ ρ → ρ < r / 2 → Tendsto (fun k : ℕ => (2 * ρ / r) ^ k) atTop (𝓝 0)) := by
  refine ⟨fun r => ?_, fun r A G K hG hA hle => ?_, fun r ρ h0 h1 => ?_⟩
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  · nlinarith [mul_le_mul_of_nonneg_right hA hG]
  · have hr : 0 < r := by linarith
    refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
    rw [div_lt_one hr]
    linarith

/-- The Hopf coefficient expanded (`#hopf`). For `a, b ∈ ℝⁿ` (the coordinate derivatives
`u_x, u_y` in an orthonormal frame) and `u_z = (a - i b)/2`, the complex-bilinear square is
`4 Σ u_z,i² = |a|² - |b|² - 2i⟨a,b⟩`, and it vanishes exactly when `|a|² = |b|²` and
`⟨a,b⟩ = 0`: equal length and orthogonality, i.e. conformality. -/
theorem hopf_square (n : ℕ) (a b : Fin n → ℝ) :
    4 * (∑ i, (((a i : ℂ) - Complex.I * (b i : ℂ)) / 2) ^ 2)
        = ((dotProduct a a - dotProduct b b : ℝ) : ℂ)
          - 2 * Complex.I * ((dotProduct a b : ℝ) : ℂ) ∧
      ((∑ i, (((a i : ℂ) - Complex.I * (b i : ℂ)) / 2) ^ 2) = 0 ↔
        dotProduct a a = dotProduct b b ∧ dotProduct a b = 0) := by
  have hmain : 4 * (∑ i, (((a i : ℂ) - Complex.I * (b i : ℂ)) / 2) ^ 2)
      = ((dotProduct a a - dotProduct b b : ℝ) : ℂ)
        - 2 * Complex.I * ((dotProduct a b : ℝ) : ℂ) := by
    simp only [dotProduct, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination ((b i : ℂ) ^ 2) * Complex.I_sq
  refine ⟨hmain, ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · rw [h, mul_zero] at hmain
    have hre := congrArg Complex.re hmain
    have him := congrArg Complex.im hmain
    simp at hre him
    constructor <;> linarith
  · have h4 : 4 * (∑ i, (((a i : ℂ) - Complex.I * (b i : ℂ)) / 2) ^ 2) = 0 := by
      rw [hmain, h1, h2]
      simp
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

/-- The chart change at infinity (`#hopf`): since `u_z = -z⁻² u_w`, the bilinear square
transforms by `Σ (-z⁻² x_i)² = z⁻⁴ Σ x_i²`, so `⟨u_z, u_z⟩ = z⁻⁴ ⟨u_w, u_w⟩`. -/
theorem hopf_chart_change (n : ℕ) (z : ℂ) (x : Fin n → ℂ) :
    (∑ i, (-(z ^ (-2 : ℤ)) * x i) ^ 2) = z ^ (-4 : ℤ) * ∑ i, x i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, neg_sq, ← zpow_natCast, ← zpow_mul]
  norm_num

/-- The Ricci trace on a plane and the minimal Gauss equation (`#trace`). For an orthonormal
frame `e₁, e₂, e₃` of a three-manifold with sectional curvatures `s₁₂, s₁₃, s₂₃`,
`Ric(e₁,e₁) + Ric(e₂,e₂) = (s₁₂ + s₁₃) + (s₁₂ + s₂₃) = R/2 + s₁₂` with scalar curvature
`R = 2(s₁₂ + s₁₃ + s₂₃)`, i.e. `tr_P Ric = R/2 + sec(P)` for `P = span(e₁, e₂)`; and for
principal curvatures `κ, -κ`, `κ(-κ) = -|II|²/2` with `|II|² = κ² + κ²`. -/
theorem trace_identities (s12 s13 s23 κ : ℝ) :
    (s12 + s13) + (s12 + s23) = 2 * (s12 + s13 + s23) / 2 + s12 ∧
      κ * (-κ) = -(κ ^ 2 + κ ^ 2) / 2 :=
  ⟨by ring, by ring⟩

end RicciFlow.MeasureTheory.BranchedSphereArea
