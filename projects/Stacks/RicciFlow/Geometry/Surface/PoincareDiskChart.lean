/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # The Poincaré disk as a chart of the hyperbolic plane

Source: Differential Geometry Stacks Project, *Ricci flow · Surfaces*, "Uniformization"
(`riemannian-geometry/ricci-flow/surfaces/uniformization.html`, anchors `#finite-radius`,
`#radial`, `#gold`, `#parameter`, `#two-turns`, `#models`).

The question on the page is how a complete metric of curvature `-1` fits inside a bounded
disk. In geodesic polar coordinates `(r, θ)` about a point, `r ≥ 0` the distance, the
hyperbolic metric is `dr² + sinh² r dθ²`. Put `ρ = tanh (r / 2)` and use `(ρ, θ)` as Euclidean
polar coordinates. With the conformal factor `λ(ρ) = 2 / (1 - ρ²)` we check

* `λ(ρ(r)) ρ'(r) = 1` (radial lengths agree) and `λ(ρ(r)) ρ(r) = sinh r` (angular lengths
  agree), so `dr² + sinh² r dθ² = λ² (dρ² + ρ² dθ²) = 4 |dz|² / (1 - |z|²)²`;
* `ρ` maps `[0, ∞)` bijectively onto `[0, 1)`, with inverse `ρ ↦ log ((1 + ρ) / (1 - ρ))`;
* the coordinate gap to the rim is `1 - ρ(r) = 2 / (e^r + 1)`: positive, strictly
  decreasing, tending to `0`, and each extra unit of distance multiplies it by about `e⁻¹`.
  No finite distance reaches `|z| = 1`.

For real `a` with `|a| < 1` the map `φ_a(z) = (z + a) / (1 + a z)` maps the open disk to
itself, satisfies `1 - |φ_a z|² = (1 - a²)(1 - |z|²) / |1 + a z|²` and
`φ_a'(z) = (1 - a²) / (1 + a z)²`, hence preserves the metric `2 |dz| / (1 - |z|²)`; its
inverse is `φ_{-a}`. It sends the circle `|z| = ρ₀` (an intrinsic circle about `0`) to the
Euclidean circle of centre `c = a (1 - ρ₀²) / (1 - a² ρ₀²)` and radius
`R = ρ₀ (1 - a²) / (1 - a² ρ₀²)`; for `0 < a < 1`, `0 < ρ₀ < 1` the Euclidean centre satisfies
`c < a = φ_a 0` (`circleCenter_lt`); that also `0 < c` is not stated here.

Finally, the page's opening obstruction: there is no continuous square root on the unit
circle.

The curvature `K = -1` of `4 |dz|² / (1 - |z|²)²` is a separate mathematical step, **not
proved here** and not supplied by a cited Lean declaration. Write the metric as `e^{2u} |dz|²`
with `D = 1 - x² - y² > 0` and `u = log 2 - log D`. Then `∂ₓu = 2x / D` and
`∂ₓ²u = 2 / D + 4x² / D²`, and likewise in `y`, so `Δu = 4 / D + 4 (x² + y²) / D² = 4 / D²`.
The formula `K = -e^{-2u} Δu` for a conformal metric then gives `K = -(D² / 4)(4 / D²) = -1`.
-/

namespace RicciFlow.Geometry.Surface.PoincareDiskChart

open Filter Topology

/-- The radial chart `ρ(r) = tanh (r / 2)`: geodesic distance `r` from the centre goes to
Euclidean radius `ρ` in the disk. Note the half angle; see `conformalFactor_rho_mul_rho`. -/
noncomputable def rho (r : ℝ) : ℝ := Real.tanh (r / 2)

/-- The conformal factor `λ(ρ) = 2 / (1 - ρ²)` of the Poincaré metric
`λ(|z|)² |dz|² = 4 |dz|² / (1 - |z|²)²` on the unit disk. -/
noncomputable def conformalFactor (ρ : ℝ) : ℝ := 2 / (1 - ρ ^ 2)

/-- The real disk automorphism `φ_a(z) = (z + a) / (1 + a z)`. It is meaningful for `|a| < 1`
and `|z| < 1`, where `1 + a z ≠ 0`. It sends `0` to `a`. -/
noncomputable def mobius (a : ℝ) (z : ℂ) : ℂ := (z + a) / (1 + a * z)

/-- The Euclidean centre `c = a (1 - ρ₀²) / (1 - a² ρ₀²)` of the image of `|z| = ρ₀`
under `φ_a`. -/
noncomputable def circleCenter (a ρ₀ : ℝ) : ℝ := a * (1 - ρ₀ ^ 2) / (1 - a ^ 2 * ρ₀ ^ 2)

/-- The Euclidean radius `R = ρ₀ (1 - a²) / (1 - a² ρ₀²)` of the image of `|z| = ρ₀`
under `φ_a`. -/
noncomputable def circleRadius (a ρ₀ : ℝ) : ℝ := ρ₀ * (1 - a ^ 2) / (1 - a ^ 2 * ρ₀ ^ 2)

/-! ### The radial chart -/

/-- `ρ(r) = (e^r - 1) / (e^r + 1)`: the half-angle tanh written with one exponential. -/
theorem rho_eq_exp (r : ℝ) : rho r = (Real.exp r - 1) / (Real.exp r + 1) := by
  have h1 : Real.exp r = Real.exp (r / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have hp := Real.exp_pos (r / 2)
  rw [rho, Real.tanh_eq, h1, Real.exp_neg]
  field_simp

/-- The derivative `ρ'(r) = 1 / (2 cosh² (r / 2))`, from `tanh = sinh / cosh` and
`cosh² - sinh² = 1`. -/
theorem hasDerivAt_rho (r : ℝ) : HasDerivAt rho (1 / (2 * Real.cosh (r / 2) ^ 2)) r := by
  have hc : Real.cosh (r / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) r := (hasDerivAt_id' r).div_const 2
  have hs := (Real.hasDerivAt_sinh (r / 2)).comp r h1
  have hch := (Real.hasDerivAt_cosh (r / 2)).comp r h1
  have hq := hs.div hch hc
  have hfun : rho = fun x => Real.sinh (x / 2) / Real.cosh (x / 2) := by
    funext x; rw [rho, Real.tanh_eq_sinh_div_cosh]
  have hv : 1 / (2 * Real.cosh (r / 2) ^ 2)
      = (Real.cosh (r / 2) * (1 / 2) * Real.cosh (r / 2)
        - Real.sinh (r / 2) * (Real.sinh (r / 2) * (1 / 2))) / Real.cosh (r / 2) ^ 2 := by
    rw [div_eq_div_iff (by positivity) (pow_ne_zero 2 hc)]
    linear_combination (-Real.cosh (r / 2) ^ 2) * Real.cosh_sq (r / 2)
  rw [hfun, hv]
  exact hq

/-- `1 - ρ(r)² = 1 / cosh² (r / 2)`. -/
theorem one_sub_rho_sq (r : ℝ) : 1 - rho r ^ 2 = 1 / Real.cosh (r / 2) ^ 2 := by
  have hc : Real.cosh (r / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos _).ne'
  rw [rho, Real.tanh_eq_sinh_div_cosh, div_pow, eq_div_iff hc, sub_mul, div_mul_cancel₀ _ hc]
  linear_combination Real.cosh_sq (r / 2)

/-- Along the chart the conformal factor is `λ(ρ(r)) = 2 cosh² (r / 2)`. -/
theorem conformalFactor_rho (r : ℝ) : conformalFactor (rho r) = 2 * Real.cosh (r / 2) ^ 2 := by
  have hc : Real.cosh (r / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos _).ne'
  rw [conformalFactor, one_sub_rho_sq]
  field_simp

/-- Radial lengths agree: `λ(ρ(r)) ρ'(r) = 1`, so the coefficient of `dr²` in the pullback of
`λ² dρ²` is `1`. -/
theorem conformalFactor_rho_mul_deriv (r : ℝ) : conformalFactor (rho r) * deriv rho r = 1 := by
  have hc : Real.cosh (r / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos _).ne'
  rw [conformalFactor_rho, (hasDerivAt_rho r).deriv]
  field_simp

/-- `sinh r = 2 sinh (r / 2) cosh (r / 2)`. -/
theorem sinh_eq_two_mul_half (r : ℝ) :
    Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
  rw [← Real.sinh_two_mul]; ring_nf

/-- Angular lengths agree: `λ(ρ(r)) ρ(r) = 2 cosh² (r/2) tanh (r/2) = sinh r`. So the
Euclidean circle of radius `ρ(r)`, whose Euclidean circumference is `2π ρ(r)`, has length
`2π λ(ρ(r)) ρ(r) = 2π sinh r` in the disk metric `λ² |dz|²`. That is the length of the
hyperbolic circle of radius `r`. -/
theorem conformalFactor_rho_mul_rho (r : ℝ) : conformalFactor (rho r) * rho r = Real.sinh r :=
  by
  have hc : Real.cosh (r / 2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [conformalFactor_rho, sinh_eq_two_mul_half r, rho, Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- `ρ'(r) / ρ(r) = 1 / sinh r`: the chart solves `dρ / ρ = dr / sinh r`. At `r = 0` both
sides are `0` by Lean's convention `x / 0 = 0`; for `r ≠ 0` this is the ordinary identity. -/
theorem deriv_rho_div_rho (r : ℝ) : deriv rho r / rho r = 1 / Real.sinh r := by
  have hc : Real.cosh (r / 2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [(hasDerivAt_rho r).deriv, rho, Real.tanh_eq_sinh_div_cosh, sinh_eq_two_mul_half r]
  rcases eq_or_ne (Real.sinh (r / 2)) 0 with hs | hs
  · simp [hs]
  · field_simp

/-- The coordinate gap to the rim: `1 - ρ(r) = 2 / (e^r + 1)`. -/
theorem one_sub_rho (r : ℝ) : 1 - rho r = 2 / (Real.exp r + 1) := by
  have hp := Real.exp_pos r
  rw [rho_eq_exp]
  field_simp
  ring

/-- `1 + ρ(r) = 2 e^r / (e^r + 1)`. -/
theorem one_add_rho (r : ℝ) : 1 + rho r = 2 * Real.exp r / (Real.exp r + 1) := by
  have hp := Real.exp_pos r
  rw [rho_eq_exp]
  field_simp
  ring

/-- The gap never closes: `0 < 1 - ρ(r)`, i.e. `ρ(r) < 1` for every finite `r`. -/
theorem one_sub_rho_pos (r : ℝ) : 0 < 1 - rho r := by
  rw [one_sub_rho]; positivity

/-- The inverse chart: for `-1 < ρ < 1`, `ρ(log ((1 + ρ) / (1 - ρ))) = ρ`. -/
theorem rho_log {ρ : ℝ} (h₁ : -1 < ρ) (h₂ : ρ < 1) :
    rho (Real.log ((1 + ρ) / (1 - ρ))) = ρ := by
  have hm : 0 < 1 - ρ := by linarith
  have hp : 0 < 1 + ρ := by linarith
  rw [rho_eq_exp, Real.exp_log (by positivity)]
  have hd : (1 + ρ) / (1 - ρ) + 1 ≠ 0 := by positivity
  rw [div_eq_iff hd]
  field_simp
  ring

/-- The inverse chart, other side: `log ((1 + ρ(r)) / (1 - ρ(r))) = r`. -/
theorem log_rho (r : ℝ) : Real.log ((1 + rho r) / (1 - rho r)) = r := by
  have hp := Real.exp_pos r
  rw [one_add_rho, one_sub_rho]
  have h : 2 * Real.exp r / (Real.exp r + 1) / (2 / (Real.exp r + 1)) = Real.exp r := by
    field_simp
  rw [h, Real.log_exp]

/-- `ρ` maps `[0, ∞)` bijectively onto `[0, 1)`: the whole hyperbolic plane fits in the open
unit disk. -/
theorem rho_bijOn : Set.BijOn rho (Set.Ici 0) (Set.Ico 0 1) := by
  refine ⟨fun r hr => ⟨?_, ?_⟩, fun x _ y _ hxy => ?_, fun ρ hρ => ?_⟩
  · rw [rho_eq_exp]
    exact div_nonneg (sub_nonneg.2 (Real.one_le_exp hr)) (by positivity)
  · linarith [one_sub_rho_pos r]
  · have h := Real.tanh_injective hxy
    linarith
  · obtain ⟨h0, h1⟩ := hρ
    refine ⟨Real.log ((1 + ρ) / (1 - ρ)), ?_, rho_log (by linarith) h1⟩
    exact Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

/-- The gap `1 - ρ(r)` strictly decreases with the distance `r`. -/
theorem strictAnti_one_sub_rho : StrictAnti fun r => 1 - rho r := by
  intro x y hxy
  simp only [one_sub_rho]
  exact div_lt_div_of_pos_left two_pos (by positivity)
    (by linarith [Real.exp_lt_exp.2 hxy])

/-- The gap tends to `0` as `r → ∞`: the disk is exhausted, but only in the limit. -/
theorem tendsto_one_sub_rho : Tendsto (fun r => 1 - rho r) atTop (𝓝 0) := by
  simp only [one_sub_rho]
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 1 Real.tendsto_exp_atTop)

/-- Each extra unit of distance multiplies the gap by a factor tending to `e⁻¹`:
`(1 - ρ(r + 1)) / (1 - ρ(r)) → exp (-1)`. -/
theorem tendsto_gap_ratio :
    Tendsto (fun r => (1 - rho (r + 1)) / (1 - rho r)) atTop (𝓝 (Real.exp (-1))) := by
  have key : ∀ r, (1 - rho (r + 1)) / (1 - rho r)
      = (1 + Real.exp (-r)) / (Real.exp 1 + Real.exp (-r)) := by
    intro r
    have hp := Real.exp_pos r
    have hp1 := Real.exp_pos 1
    rw [one_sub_rho, one_sub_rho, Real.exp_add, Real.exp_neg]
    field_simp
  simp only [key]
  have h0 := Real.tendsto_exp_neg_atTop_nhds_zero
  have hq := (tendsto_const_nhds (x := (1 : ℝ)).add h0).div
    (tendsto_const_nhds (x := Real.exp 1).add h0) (by positivity)
  convert hq using 2
  simp [Real.exp_neg]

/-! ### Disk automorphisms -/

/-- `φ_a(0) = a`: the intrinsic centre `0` moves to `a`. -/
theorem mobius_zero (a : ℝ) : mobius a 0 = a := by
  simp [mobius]

/-- For `|a| < 1` and `|z| < 1` the denominator `1 + a z` is nonzero, since `|a z| < 1`. -/
theorem one_add_mul_ne_zero {a : ℝ} {z : ℂ} (ha : |a| < 1) (hz : ‖z‖ < 1) :
    1 + (a : ℂ) * z ≠ 0 := by
  intro h
  have h1 : (a : ℂ) * z = -1 := by linear_combination h
  have h2 : |a| * ‖z‖ = 1 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, h1, norm_neg, norm_one]
  have h3 : |a| * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg z) ha.le
  linarith

/-- The key identity `1 - |φ_a z|² = (1 - a²)(1 - |z|²) / |1 + a z|²`, from
`|1 + a z|² - |z + a|² = (1 - a²)(1 - |z|²)` (here `a` is real). -/
theorem one_sub_norm_mobius_sq {a : ℝ} {z : ℂ} (ha : |a| < 1) (hz : ‖z‖ < 1) :
    1 - ‖mobius a z‖ ^ 2 = (1 - a ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + a * z‖ ^ 2 := by
  have hn : ‖1 + (a : ℂ) * z‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 (one_add_mul_ne_zero ha hz))
  rw [mobius, norm_div, div_pow, eq_div_iff hn, sub_mul, div_mul_cancel₀ _ hn]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im]
  ring

/-- `φ_a` maps the open unit disk into itself (uses `|a| < 1` through the key identity). -/
theorem norm_mobius_lt_one {a : ℝ} {z : ℂ} (ha : |a| < 1) (hz : ‖z‖ < 1) :
    ‖mobius a z‖ < 1 := by
  have h := one_sub_norm_mobius_sq ha hz
  have ha2 : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).2 ha
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hn : 0 < ‖1 + (a : ℂ) * z‖ := norm_pos_iff.2 (one_add_mul_ne_zero ha hz)
  have hpos : 0 < (1 - a ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + a * z‖ ^ 2 := by
    apply div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  nlinarith [norm_nonneg (mobius a z)]

/-- The complex derivative `φ_a'(z) = (1 - a²) / (1 + a z)²` (quotient rule). -/
theorem hasDerivAt_mobius {a : ℝ} {z : ℂ} (ha : |a| < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mobius a) ((1 - (a : ℂ) ^ 2) / (1 + a * z) ^ 2) z := by
  have hne := one_add_mul_ne_zero ha hz
  have h1 : HasDerivAt (fun w : ℂ => w + a) 1 z := (hasDerivAt_id' z).add_const _
  have h2 : HasDerivAt (fun w : ℂ => 1 + a * w) (a * 1) z :=
    ((hasDerivAt_id' z).const_mul (a : ℂ)).const_add 1
  have hq := h1.div h2 hne
  rw [show (1 - (a : ℂ) ^ 2) / (1 + a * z) ^ 2
      = (1 * (1 + a * z) - (z + a) * (a * 1)) / (1 + a * z) ^ 2 by ring]
  exact hq

/-- `φ_a` preserves the Poincaré metric `2 |dz| / (1 - |z|²)`:
`|φ_a'(z)| / (1 - |φ_a z|²) = 1 / (1 - |z|²)`. Uses `1 - a² ≠ 0` and `1 + a z ≠ 0`. -/
theorem norm_deriv_mobius_div {a : ℝ} {z : ℂ} (ha : |a| < 1) (hz : ‖z‖ < 1) :
    ‖deriv (mobius a) z‖ / (1 - ‖mobius a z‖ ^ 2) = 1 / (1 - ‖z‖ ^ 2) := by
  have ha2 : 0 < 1 - a ^ 2 := by linarith [(sq_lt_one_iff_abs_lt_one a).2 ha]
  have hn : ‖1 + (a : ℂ) * z‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 (one_add_mul_ne_zero ha hz))
  have hc : ‖(1 : ℂ) - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
    rw [show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg ha2.le]
  rw [(hasDerivAt_mobius ha hz).deriv, one_sub_norm_mobius_sq ha hz, norm_div, norm_pow, hc,
    div_div_div_cancel_right₀ hn, div_mul_cancel_left₀ ha2.ne', one_div]

/-- `φ_{-a}` inverts `φ_a` on the open disk. -/
theorem mobius_neg_mobius {a : ℝ} {z : ℂ} (ha : |a| < 1) (hz : ‖z‖ < 1) :
    mobius (-a) (mobius a z) = z := by
  have hne := one_add_mul_ne_zero ha hz
  have ha2 : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := by
    rw [show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (by linarith [(sq_lt_one_iff_abs_lt_one a).2 ha] : (1 - a ^ 2 : ℝ) ≠ 0)
  have e1 : mobius a z + ((-a : ℝ) : ℂ) = z * (1 - (a : ℂ) ^ 2) / (1 + a * z) := by
    rw [mobius, eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]
    push_cast; ring
  have e2 : 1 + ((-a : ℝ) : ℂ) * mobius a z = (1 - (a : ℂ) ^ 2) / (1 + a * z) := by
    rw [mobius, eq_div_iff hne, add_mul, mul_assoc, div_mul_cancel₀ _ hne]
    push_cast; ring
  change (mobius a z + ((-a : ℝ) : ℂ)) / (1 + ((-a : ℝ) : ℂ) * mobius a z) = z
  rw [e1, e2, div_div_div_cancel_right₀ hne, mul_div_assoc, div_self ha2, mul_one]

/-! ### Intrinsic circles become off-centre Euclidean circles -/

/-- `φ_a` sends the circle `|z| = ρ₀` to the Euclidean circle with centre
`c = a (1 - ρ₀²) / (1 - a² ρ₀²)` and radius `R = ρ₀ (1 - a²) / (1 - a² ρ₀²)`.
With `k = (1 - a²) / (1 - a² ρ₀²)` one has `z + a - c (1 + a z) = k (z + a ρ₀²)` and
`R = ρ₀ k`, and `|z + a ρ₀²|² = ρ₀² |1 + a z|²` on `|z| = ρ₀`. The hypotheses `|a| < 1` and
`ρ₀ < 1` keep `1 + a z` and `1 - a² ρ₀²` away from `0`. -/
theorem norm_mobius_sub_circleCenter {a ρ₀ : ℝ} {z : ℂ} (ha : |a| < 1) (hρ₁ : ρ₀ < 1)
    (hz : ‖z‖ = ρ₀) :
    ‖mobius a z - circleCenter a ρ₀‖ = circleRadius a ρ₀ := by
  have hne := one_add_mul_ne_zero ha (hz ▸ hρ₁)
  have hρ₀ : 0 ≤ ρ₀ := hz ▸ norm_nonneg z
  have ha2 : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).2 ha
  have hD : 0 < 1 - a ^ 2 * ρ₀ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right ha2.le (sq_nonneg ρ₀)]
  have hD' : 1 - a ^ 2 * ρ₀ ^ 2 ≠ 0 := hD.ne'
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (1 - a ^ 2) / (1 - a ^ 2 * ρ₀ ^ 2) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := hk ▸ div_nonneg (by linarith) hD.le
  have e1 : z.re + a - circleCenter a ρ₀ * (1 + a * z.re) = k * (z.re + a * ρ₀ ^ 2) := by
    rw [hk, circleCenter]; field_simp; ring
  have e2 : z.im - circleCenter a ρ₀ * (a * z.im) = k * z.im := by
    rw [hk, circleCenter]; field_simp; ring
  have e3 : circleRadius a ρ₀ = ρ₀ * k := by rw [hk, circleRadius]; ring
  have hz2 : z.re * z.re + z.im * z.im = ρ₀ ^ 2 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz]
  have key : mobius a z - circleCenter a ρ₀
      = (z + a - circleCenter a ρ₀ * (1 + a * z)) / (1 + a * z) := by
    rw [mobius, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
  rw [key, norm_div, div_eq_iff (norm_ne_zero_iff.2 hne), e3,
    ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hρ₀ hk0) (norm_nonneg _)), mul_pow,
    Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.sub_im,
    Complex.add_im, Complex.mul_im]
  linear_combination
    (z.re + a - circleCenter a ρ₀ * (1 + a * z.re) + k * (z.re + a * ρ₀ ^ 2)) * e1
    + (z.im - circleCenter a ρ₀ * (a * z.im) + k * z.im) * e2
    + k ^ 2 * (1 - a ^ 2 * ρ₀ ^ 2) * hz2

/-- For `0 < a < 1` and `0 < ρ₀ < 1` the Euclidean centre `c` of the image circle lies strictly
nearer the origin than the intrinsic centre `φ_a 0 = a`:
`a - c = a ρ₀² (1 - a²) / (1 - a² ρ₀²) > 0`. -/
theorem circleCenter_lt {a ρ₀ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ < 1) :
    circleCenter a ρ₀ < a := by
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith
  have hρ2 : ρ₀ ^ 2 < 1 := by nlinarith
  have hD : 0 < 1 - a ^ 2 * ρ₀ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hρ2.le (sq_nonneg a)]
  have hpos := mul_pos (mul_pos ha₀ (pow_pos hρ₀ 2)) ha2
  rw [circleCenter, div_lt_iff₀ hD]
  nlinarith [hpos]

/-! ### No continuous square root on the circle -/

/-- There is no continuous `g : S¹ → ℂ` with `g(z)² = z`. Along `t ↦ e^{it}` the function
`h(t) = g(e^{it}) e^{-it/2}` is continuous with `h(t)² = 1`, so `Re h(t) ≠ 0`; but
`h(2π) = -h(0)`, so `Re h` changes sign on `[0, 2π]` and must vanish somewhere. -/
theorem not_exists_continuous_sqrt :
    ¬ ∃ g : Circle → ℂ, Continuous g ∧ ∀ z : Circle, g z ^ 2 = z := by
  rintro ⟨g, hg, hsq⟩
  set h : ℝ → ℂ := fun t => g (Circle.exp t) * Complex.exp (-((t : ℂ) / 2) * Complex.I)
    with hh
  have hcont : Continuous fun t => (h t).re := by
    refine Complex.continuous_re.comp ((hg.comp Circle.exp.continuous).mul ?_)
    fun_prop
  have hsq1 : ∀ t, h t ^ 2 = 1 := by
    intro t
    have e : Complex.exp (-((t : ℂ) / 2) * Complex.I) ^ 2 = Complex.exp (-(t * Complex.I)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hh, mul_pow, hsq, Circle.coe_exp, e, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero]
  have hre : ∀ t, (h t).re ≠ 0 := by
    intro t h0
    have e := congrArg Complex.re (hsq1 t)
    rw [sq, Complex.mul_re, h0, Complex.one_re] at e
    nlinarith [sq_nonneg (h t).im]
  have h2pi : h (2 * Real.pi) = - h 0 := by
    have e : -(((2 * Real.pi : ℝ) : ℂ) / 2) * Complex.I = -(Real.pi * Complex.I) := by
      push_cast; ring
    simp only [hh]
    rw [e, Complex.exp_neg, Complex.exp_pi_mul_I, Circle.exp_two_pi, ← Circle.exp_zero]
    simp
  obtain ⟨t, -, ht⟩ : (0 : ℝ) ∈ (fun t => (h t).re) '' Set.uIcc 0 (2 * Real.pi) := by
    apply intermediate_value_uIcc hcont.continuousOn
    rw [Set.mem_uIcc]
    simp only [h2pi, Complex.neg_re]
    rcases le_total (h 0).re 0 with h0 | h0
    · exact Or.inl ⟨h0, by linarith⟩
    · exact Or.inr ⟨by linarith, h0⟩
  exact hre t ht

end RicciFlow.Geometry.Surface.PoincareDiskChart
