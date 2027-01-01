/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Fillings of two coaxial wires, and the exponent of the isoperimetric inequality

Source: Geometric Measure Theory, Chapter 7, §10, "An isoperimetric inequality for integral
cycles", page `/geometric-measure-theory/cycle-bound.html`. This file checks the explicit
calculations on that page. It does not formalize currents, mass or the Federer–Fleming
inequality `M(F) ≤ C_k M(T)^{1 + 1/k}` of the boxed item `#statement` (not proved here).
Lean checks numbers and integrals. That these numbers are the areas of the named surfaces, and
that the surfaces are fillings of the given boundary, are the page's claims, not proved here.
Also not proved here: that the two disks are minimizing (fold-out `#sharp`).

**Two wires.** Two unit circles lie in the planes `x = ± a`, centred on the `x`-axis, at
separation `d = 2a`.

* Fold-out `#areas`. The page says that coning a unit circle to the origin gives a cone of
  slant height `√(1 + a²)` whose area is the integral `∫₀¹ 2π r √(1 + a²) dr`, and that the
  two flat unit disks have total area `2π`. Lean evaluates the integral as `π √(1 + a²)`
  (`wireCone_area`).
* The paragraph right after fold-out `#areas`. The two cone areas add to `2π √(1 + a²)`, which
  grows without bound as `a` increases (`tendsto_twoCones_atTop`), while the disks have area
  `2π` and the total length of the wires stays `4π`. Two elementary comparisons are added here,
  not stated on the page: `2π ≤ 2π √(1 + a²)` (`twoDisks_le_twoCones`), with equality exactly
  when `a = 0` (`twoCones_eq_twoDisks_iff`). The figure
  `#two-cones` at separation `3.50` (so `a = 7/4`) shows "Top area 4.031" (area divided by
  `π`) and slant height `2.016`; these are `√65 / 2` and `√65 / 4` (`twoCones_widget`).
* Paragraph `#cylinder` and the paragraph after it. With the right circle reversed, the
  page's cylinder of radius one and length `d` has area `2π d`, against `2π` for the disks;
  `cylinder_compare` records when each number is smaller.
* Fold-out `#bend`. Bend the cylinder inward: the radius at distance `t` from the left rim is
  `r_ε(t) = 1 - ε sin(π t / d)` (`bentRadius`), with `t`-derivative
  `r'_ε(t) = -(ε π / d) cos(π t / d)` (`bentRadiusDeriv`, checked by `hasDerivAt_bentRadius`),
  and the page gives the surface of revolution the area
  `A(ε) = 2π ∫₀^d r_ε √(1 + (r'_ε)²) dt`; `bentArea` is defined by this integral. As on the
  page take `d > 0` and `|ε| < 1`, so the profile is positive, with `0 < ε < 1` for the inward
  bend; for `ε > 1` the signed integrand is no longer the area density. We prove
  `∫₀^d sin(π t / d) dt = 2d/π` and `∫₀^d cos²(π t / d) dt = d/2`, the value
  `A(0) = 2π d`, and for `d > 0`, `|ε| ≤ 1` the two-sided bound
  `2π d - 4 d ε ≤ A(ε) ≤ 2π d - 4 d ε + π³ ε² (1 + |ε|) / (2d)` (`bentArea_bounds`).
  Consequently `A'(0) = -4d` (`hasDerivAt_bentArea`) and `A(ε) < 2π d` whenever
  `0 < ε < min 1 (4d²/π³)` (`bentArea_lt_cylinder`). The page concludes that the cylinder is
  never area minimizing, and that at `d = 1`, where cylinder and disks both have area `2π`,
  neither is. That conclusion also needs the page's claims that the bent surface fills the
  same boundary and that `bentArea` is its area; these are not proved here.
  The page obtains `A'(0)` by differentiating under the integral sign; here the derivative
  comes from the two-sided bound instead, which also gives the explicit range of `ε`.
* Fold-out `#scale`. The paragraph before it (section `#inequality`) says that a bound by a
  single power valid at every scale must have power `(k + 1)/k`; the fold-out gives the
  calculation. If `λ^{k+1} b ≤ C λ^{k p} m^p` holds at every scale `λ > 0` with `b > 0`, then
  `k p = k + 1` (`exponent_eq_of_scaling`).
* Paragraph `#zero` (section `#inequality`, after fold-out `#scale`, not inside it). For
  `x ≠ y` the unit vector `u = (y - x)/|y - x|` has norm one and `⟨y - x, u⟩ = |y - x|`
  (`segment_test`). This is only the computation used when the page tests the boundary
  `δ_y - δ_x` against the linear coordinate in the direction `u`; the mass comparison itself
  is not proved here.
-/

namespace RicciFlow.MeasureTheory.TwoWireFillings

open Real Filter Topology Asymptotics

/-! ### Cones versus disks (fold-out `#areas` and the paragraph after it) -/

/-- **Area of one cone over a unit wire.** On the page (fold-out `#areas`), a cone of base
radius `1` and slant height `s = √(1 + a²)` (vertex at distance `a` from the plane of the
circle) has area `∫₀¹ 2π r s dr`: the circle of radius `r` on the cone has length `2π r`, and
moving it by `dr` sweeps a band of slant width `s dr`. That area formula and the slant height
are the page's; this theorem takes `√(1 + a²)` as given and evaluates the integral as `π s`. -/
theorem wireCone_area (a : ℝ) :
    (∫ r in (0 : ℝ)..1, 2 * π * r * √(1 + a ^ 2)) = π * √(1 + a ^ 2) := by
  have h : (fun r : ℝ => 2 * π * r * √(1 + a ^ 2)) = fun r => 2 * π * √(1 + a ^ 2) * r := by
    funext r; ring
  rw [h, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- `1 ≤ √(1 + a²)` for every real `a`. -/
private lemma one_le_sqrt_one_add_sq (a : ℝ) : 1 ≤ √(1 + a ^ 2) :=
  Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg a])

/-- **The two disks never lose to the two cones.** On the page, the two cones to the origin
over the unit circles in the planes `x = ± a` have total area `2π √(1 + a²)`, and the two flat
unit disks have area `2π`. This theorem is the inequality `2π ≤ 2π √(1 + a²)` between these
numbers; only `√(1 + a²) ≥ 1` is used. -/
theorem twoDisks_le_twoCones (a : ℝ) : 2 * π ≤ 2 * π * √(1 + a ^ 2) := by
  have h := mul_le_mul_of_nonneg_left (one_le_sqrt_one_add_sq a) (by positivity : 0 ≤ 2 * π)
  linarith

/-- **Equality of the two cone fillings and the two disks** happens only when the circles
coincide, `a = 0`. -/
theorem twoCones_eq_twoDisks_iff (a : ℝ) : 2 * π * √(1 + a ^ 2) = 2 * π ↔ a = 0 := by
  constructor
  · intro h
    have hs : √(1 + a ^ 2) = 1 :=
      mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (h.trans (mul_one _).symm)
    have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + a ^ 2)
    rw [hs] at hsq
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  · rintro rfl
    simp

/-- **The cone estimate depends on a radius.** The total area `2π √(1 + a²)` of the two cones
tends to `+∞` as the half-separation `a` tends to `+∞`, although the total length `4π` of the
two wires does not change. It is bounded below by `2π a`. -/
theorem tendsto_twoCones_atTop :
    Filter.Tendsto (fun a : ℝ => 2 * π * √(1 + a ^ 2)) Filter.atTop Filter.atTop := by
  refine tendsto_atTop_mono (fun a => ?_) (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * π))
  have h1 : |a| ≤ √(1 + a ^ 2) := Real.abs_le_sqrt (by linarith)
  have h2 := mul_le_mul_of_nonneg_left ((le_abs_self a).trans h1) (by positivity : 0 ≤ 2 * π)
  simpa using h2

/-- **The figure `#two-cones` at separation `3.50`.** Here `a = 7/4`, so the two cones have
area `π · 2√(1 + a²) = π · √65 / 2 ≈ π · 4.031` and slant height `√(1 + a²) = √65 / 4 ≈ 2.016`,
while the disks have area `2π`. -/
theorem twoCones_widget :
    2 * √(1 + (7 / 4 : ℝ) ^ 2) = √65 / 2 ∧ √(1 + (7 / 4 : ℝ) ^ 2) = √65 / 4 := by
  have h : √(1 + (7 / 4 : ℝ) ^ 2) = √65 / 4 := by
    rw [show (1 + (7 / 4 : ℝ) ^ 2) = (√65 / 4) ^ 2 by
      rw [div_pow (√65) 4 2, Real.sq_sqrt (by norm_num)]; norm_num]
    exact Real.sqrt_sq (by positivity)
  refine ⟨?_, h⟩
  rw [h]
  ring

/-! ### The cylinder (paragraph `#cylinder`) -/

/-- **Cylinder against disks.** For the reversed right circle, the cylinder of radius one and
length `d` has area `2π d` and the two disks have area `2π`. The cylinder is smaller exactly
when `d < 1` and the two areas agree exactly when `d = 1`. (At `d = 1/2` the cylinder has
half the area of the disks.) -/
theorem cylinder_compare (d : ℝ) :
    (2 * π * d < 2 * π ↔ d < 1) ∧ (2 * π * d = 2 * π ↔ d = 1) := by
  have hπ : 0 < 2 * π := by positivity
  refine ⟨⟨fun h => lt_of_mul_lt_mul_left (by linarith : 2 * π * d < 2 * π * 1) hπ.le,
    fun h => by have := mul_lt_mul_of_pos_left h hπ; linarith⟩,
    ⟨fun h => mul_left_cancel₀ hπ.ne' (h.trans (mul_one _).symm), fun h => by rw [h, mul_one]⟩⟩

/-! ### The inward-bent cylinder (fold-out `#bend`) -/

/-- The radius `r_ε(t) = 1 - ε sin(π t / d)` of the bent cylinder at distance `t` from the
left rim, `0 ≤ t ≤ d`. Both rims keep radius one and `r_ε(d/2) = 1 - ε`. For `d > 0` and
`|ε| < 1` the profile is positive, and `0 < ε < 1` bends the surface inward. At `ε = 1` the
neck pinches; for `ε > 1` the signed value `r_ε` is negative near the middle (`-2` at `ε = 3`,
a distance two from the axis), and the integrand below is no longer the area density. -/
noncomputable def bentRadius (d ε t : ℝ) : ℝ := 1 - ε * sin (π * t / d)

/-- The `t`-derivative `r'_ε(t) = -(ε π / d) cos(π t / d)` of `bentRadius` (see
`hasDerivAt_bentRadius`). -/
noncomputable def bentRadiusDeriv (d ε t : ℝ) : ℝ := -(ε * π / d) * cos (π * t / d)

/-- The integral `A(ε) = 2π ∫₀^d r_ε √(1 + (r'_ε)²) dt` with `r_ε = bentRadius d ε`. This is
a definition by the integral, not derived here as a surface area. The page (fold-out `#bend`)
identifies it with the area of the surface of revolution of radius `r_ε`: the circle at
parameter `t` has length `2π r_ε(t)`, the meridian has length `√(1 + (r'_ε)²)` per unit `t`,
and the two directions are orthogonal. -/
noncomputable def bentArea (d ε : ℝ) : ℝ :=
  2 * π * ∫ t in (0 : ℝ)..d, bentRadius d ε t * √(1 + bentRadiusDeriv d ε t ^ 2)

/-- `bentRadiusDeriv` is the derivative of `bentRadius` in `t`. No hypothesis on `d` is needed:
for `d = 0` Lean's convention `x / 0 = 0` makes both sides constant `1` and `0`. -/
theorem hasDerivAt_bentRadius (d ε t : ℝ) :
    HasDerivAt (bentRadius d ε) (bentRadiusDeriv d ε t) t := by
  have h1 : HasDerivAt (fun t : ℝ => π * t / d) (π / d) t := by
    simpa using ((hasDerivAt_id t).const_mul π).div_const d
  have h2 := (h1.sin.const_mul ε).const_sub 1
  have e : bentRadiusDeriv d ε t = -(ε * (cos (π * t / d) * (π / d))) := by
    unfold bentRadiusDeriv; ring
  rw [e]
  exact h2

/-- `∫₀^d sin(π t / d) dt = 2d/π`, by the substitution `u = π t / d` and `∫₀^π sin = 2`.
It holds for every real `d` (for `d = 0` both sides vanish). -/
theorem integral_sin_pi_div (d : ℝ) :
    (∫ t in (0 : ℝ)..d, sin (π * t / d)) = 2 * d / π := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  have hc : π / d ≠ 0 := div_ne_zero pi_ne_zero hd
  have h := intervalIntegral.integral_comp_mul_left (fun x => sin x) hc (a := 0) (b := d)
  have e : (fun t : ℝ => sin (π * t / d)) = fun t => sin (π / d * t) := by
    funext t; congr 1; ring
  rw [e, h, integral_sin, smul_eq_mul, mul_zero, cos_zero, div_mul_cancel₀ π hd, cos_pi,
    inv_div]
  ring

/-- `∫₀^d cos²(π t / d) dt = d/2`, by the substitution `u = π t / d` and `∫₀^π cos² = π/2`.
It holds for every real `d`. -/
theorem integral_cos_sq_pi_div (d : ℝ) :
    (∫ t in (0 : ℝ)..d, cos (π * t / d) ^ 2) = d / 2 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  have hc : π / d ≠ 0 := div_ne_zero pi_ne_zero hd
  have h := intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) hc (a := 0) (b := d)
  have e : (fun t : ℝ => cos (π * t / d) ^ 2) = fun t => cos (π / d * t) ^ 2 := by
    funext t; congr 2; ring
  rw [e, h, integral_cos_sq, smul_eq_mul, mul_zero, div_mul_cancel₀ π hd, sin_pi, sin_zero,
    inv_div]
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- With `ε = 0` the bent cylinder is the round cylinder, of area `2π d`. -/
theorem bentArea_zero (d : ℝ) : bentArea d 0 = 2 * π * d := by
  simp [bentArea, bentRadius, bentRadiusDeriv]

/-- **Two-sided bound for the area of the bent cylinder.** For `d > 0` and `|ε| ≤ 1`,
`2π d - 4 d ε ≤ A(ε) ≤ 2π d - 4 d ε + π³ ε² (1 + |ε|) / (2d)`.

The hypothesis `|ε| ≤ 1` gives `0 ≤ r_ε ≤ 1 + |ε|`. For the lower bound, `√(1 + (r'_ε)²) ≥ 1`
and `r_ε ≥ 0` give `r_ε ≤ r_ε √(1 + (r'_ε)²)`, and `∫₀^d r_ε = d - 2dε/π`. For the upper bound,
`√(1 + x) ≤ 1 + x/2` and `0 ≤ r_ε ≤ 1 + |ε|` give
`r_ε √(1 + (r'_ε)²) ≤ r_ε + (1 + |ε|)(r'_ε)²/2`, and `∫₀^d (r'_ε)² = ε² π² / (2d)`.
`d > 0` orients the interval so that pointwise inequalities integrate. -/
theorem bentArea_bounds {d ε : ℝ} (hd : 0 < d) (hε : |ε| ≤ 1) :
    2 * π * d - 4 * d * ε ≤ bentArea d ε ∧
      bentArea d ε ≤ 2 * π * d - 4 * d * ε + π ^ 3 * ε ^ 2 * (1 + |ε|) / (2 * d) := by
  have hπ : π ≠ 0 := pi_ne_zero
  have hd0 : d ≠ 0 := hd.ne'
  have hρ : ∀ t, 0 ≤ bentRadius d ε t ∧ bentRadius d ε t ≤ 1 + |ε| := by
    intro t
    have h1 : |ε * sin (π * t / d)| ≤ |ε| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    have h2 := abs_le.mp (h1.trans hε)
    have h3 := abs_le.mp h1
    simp only [bentRadius]
    constructor <;> linarith [h2.2, h3.1]
  set K : ℝ := (1 + |ε|) / 2 * (ε * π / d) ^ 2 with hK
  have hcρ : Continuous (bentRadius d ε) := by unfold bentRadius; fun_prop
  have hcg : Continuous fun t => bentRadius d ε t * √(1 + bentRadiusDeriv d ε t ^ 2) := by
    unfold bentRadius bentRadiusDeriv; fun_prop
  have hcc : Continuous fun t : ℝ => K * cos (π * t / d) ^ 2 := by fun_prop
  have hcu : Continuous fun t => bentRadius d ε t + K * cos (π * t / d) ^ 2 := hcρ.add hcc
  have hintρ : (∫ t in (0 : ℝ)..d, bentRadius d ε t) = d - ε * (2 * d / π) := by
    have hs : Continuous fun t : ℝ => ε * sin (π * t / d) := by fun_prop
    simp only [bentRadius]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 d)
      (hs.intervalIntegrable 0 d), intervalIntegral.integral_const_mul, integral_sin_pi_div]
    simp
  have hintu : (∫ t in (0 : ℝ)..d, (bentRadius d ε t + K * cos (π * t / d) ^ 2)) =
      (d - ε * (2 * d / π)) + K * (d / 2) := by
    rw [intervalIntegral.integral_add (hcρ.intervalIntegrable 0 d) (hcc.intervalIntegrable 0 d),
      intervalIntegral.integral_const_mul, integral_cos_sq_pi_div, hintρ]
  have hlow : (∫ t in (0 : ℝ)..d, bentRadius d ε t) ≤
      ∫ t in (0 : ℝ)..d, bentRadius d ε t * √(1 + bentRadiusDeriv d ε t ^ 2) := by
    refine intervalIntegral.integral_mono_on hd.le (hcρ.intervalIntegrable 0 d)
      (hcg.intervalIntegrable 0 d) (fun t _ => ?_)
    exact le_mul_of_one_le_right (hρ t).1 (one_le_sqrt_one_add_sq _)
  have hup : (∫ t in (0 : ℝ)..d, bentRadius d ε t * √(1 + bentRadiusDeriv d ε t ^ 2)) ≤
      ∫ t in (0 : ℝ)..d, (bentRadius d ε t + K * cos (π * t / d) ^ 2) := by
    refine intervalIntegral.integral_mono_on hd.le (hcg.intervalIntegrable 0 d)
      (hcu.intervalIntegrable 0 d) (fun t _ => ?_)
    have e : bentRadiusDeriv d ε t ^ 2 = (ε * π / d) ^ 2 * cos (π * t / d) ^ 2 := by
      simp only [bentRadiusDeriv]; ring
    have hP : 0 ≤ (ε * π / d) ^ 2 * cos (π * t / d) ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left
      (Real.sqrt_one_add_le (x := bentRadiusDeriv d ε t ^ 2)
        (by nlinarith [sq_nonneg (bentRadiusDeriv d ε t)]))
      (hρ t).1
    rw [e] at h1
    rw [e, hK]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hρ t).2) hP]
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have e1 : π * (2 * d / π) = 2 * d := by field_simp
  unfold bentArea
  constructor
  · calc 2 * π * d - 4 * d * ε = 2 * π * (d - ε * (2 * d / π)) := by
          linear_combination (2 * ε) * e1
      _ ≤ _ := by rw [← hintρ]; exact mul_le_mul_of_nonneg_left hlow h2π
  · calc _ ≤ 2 * π * ((d - ε * (2 * d / π)) + K * (d / 2)) := by
          rw [← hintu]; exact mul_le_mul_of_nonneg_left hup h2π
      _ = _ := by
          rw [hK]
          field_simp
          ring

/-- **The bent cylinder has `A'(0) = -4d`.** For `d > 0`, the two-sided bound
`bentArea_bounds` gives `|A(ε) - (2π d - 4 d ε)| ≤ π³ ε² / d` for `|ε| < 1`, and a remainder
of order `ε²` has derivative zero. No differentiation under the integral sign is used. -/
theorem hasDerivAt_bentArea {d : ℝ} (hd : 0 < d) : HasDerivAt (bentArea d) (-4 * d) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_id one_lt_two)
  refine IsBigO.of_bound (π ^ 3 / d) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  obtain ⟨h1, h2⟩ := bentArea_bounds hd hh.le
  simp only [zero_add, bentArea_zero, smul_eq_mul, Real.norm_eq_abs]
  have hB : π ^ 3 * h ^ 2 * (1 + |h|) / (2 * d) ≤ π ^ 3 / d * |h ^ 2| := by
    rw [div_le_iff₀ (by positivity)]
    have e : π ^ 3 / d * |h ^ 2| * (2 * d) = 2 * π ^ 3 * h ^ 2 := by
      rw [abs_pow, sq_abs]; field_simp
    rw [e]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ π ^ 3 * h ^ 2)
      (by linarith : (0 : ℝ) ≤ 1 - |h|)]
  have hc : 0 ≤ π ^ 3 / d * |h ^ 2| := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- **Bending inward lowers the area.** For `d > 0` and `0 < ε < min 1 (4d²/π³)`, the integral
`bentArea d ε` is less than `2π d = bentArea d 0`. With `ε < 1` the upper bound of
`bentArea_bounds` has error `π³ ε² (1 + ε)/(2d) < π³ ε² / d`, and `ε < 4d²/π³` makes this
smaller than the gain `4 d ε`. Only this numeric inequality is proved. The page concludes that
the cylinder is never area minimizing and that at `d = 1`, where `2π` is also the area of the
two disks, neither filling is; that needs the page's claims that the bent surface fills the
same boundary and that `bentArea` is its area, which are not proved here. -/
theorem bentArea_lt_cylinder {d ε : ℝ} (hd : 0 < d) (hε₀ : 0 < ε)
    (hε : ε < min 1 (4 * d ^ 2 / π ^ 3)) : bentArea d ε < 2 * π * d := by
  have hε1 : ε < 1 := lt_of_lt_of_le hε (min_le_left _ _)
  have hε2 : ε * π ^ 3 < 4 * d ^ 2 :=
    (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hε (min_le_right _ _))
  have habs : |ε| = ε := abs_of_pos hε₀
  obtain ⟨-, h2⟩ := bentArea_bounds hd (by rw [habs]; exact hε1.le)
  rw [habs] at h2
  have hlt : π ^ 3 * ε ^ 2 * (1 + ε) / (2 * d) < 4 * d * ε := by
    rw [div_lt_iff₀ (by positivity)]
    have i1 : π ^ 3 * ε ^ 2 * (1 + ε) < π ^ 3 * ε ^ 2 * 2 :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have i3 : 2 * ε * (ε * π ^ 3) < 2 * ε * (4 * d ^ 2) :=
      mul_lt_mul_of_pos_left hε2 (by positivity)
    nlinarith
  linarith

/-! ### The exponent (fold-out `#scale`) -/

/-- **Scaling forces the exponent `(k + 1)/k`.** Suppose `b > 0` (the least filling mass of a
fixed nonzero cycle of mass `m`) and, for every scale `λ > 0`,
`λ^{k+1} b ≤ C λ^{k p} m^p` (powers are real powers). Then `k p = k + 1`. Dividing by
`λ^{k+1}` gives `b ≤ C m^p λ^{kp - k - 1}`; if `kp < k + 1` the right side tends to `0` as
`λ → ∞`, and if `kp > k + 1` it tends to `0` as `λ → 0⁺`, contradicting `b > 0`.

The page assumes `k ≥ 1` and `m > 0`; neither is needed for this implication (for `k = 0` the
hypothesis cannot hold, since `λ b ≤ C m^p` fails for large `λ`). -/
theorem exponent_eq_of_scaling {k : ℕ} {b C m p : ℝ} (hb : 0 < b)
    (h : ∀ l : ℝ, 0 < l → l ^ ((k : ℝ) + 1) * b ≤ C * l ^ ((k : ℝ) * p) * m ^ p) :
    (k : ℝ) * p = k + 1 := by
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (k : ℝ) * p - (k + 1) := ⟨_, rfl⟩
  have key : ∀ l : ℝ, 0 < l → b ≤ C * m ^ p * l ^ e := by
    intro l hl
    have h1 := h l hl
    have hpos : 0 < l ^ ((k : ℝ) + 1) := Real.rpow_pos_of_pos hl _
    have hsplit : l ^ ((k : ℝ) * p) = l ^ e * l ^ ((k : ℝ) + 1) := by
      rw [← Real.rpow_add hl, he]; congr 1; ring
    rw [hsplit] at h1
    have h3 : l ^ ((k : ℝ) + 1) * b ≤ l ^ ((k : ℝ) + 1) * (C * m ^ p * l ^ e) := by
      calc _ ≤ _ := h1
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hpos
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hT : Tendsto (fun l : ℝ => C * m ^ p * l ^ e) atTop (𝓝 0) := by
      have h0 := tendsto_rpow_neg_atTop (y := -e) (by linarith)
      simp only [neg_neg] at h0
      simpa using h0.const_mul (C * m ^ p)
    obtain ⟨l, hl1, hl2⟩ := ((hT.eventually (gt_mem_nhds hb)).and (eventually_gt_atTop 0)).exists
    linarith [key l hl2]
  · have hc : ContinuousAt (fun l : ℝ => C * m ^ p * l ^ e) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 e (Or.inr (by linarith)))
    have h0 : C * m ^ p * (0 : ℝ) ^ e = 0 := by
      rw [Real.zero_rpow (by linarith)]
      ring
    have hT : Tendsto (fun l : ℝ => C * m ^ p * l ^ e) (𝓝[>] 0) (𝓝 0) := by
      have h4 := hc.tendsto
      rw [h0] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    obtain ⟨l, hl1, hl2⟩ := ((hT.eventually (gt_mem_nhds hb)).and self_mem_nhdsWithin).exists
    linarith [key l hl2]

/-! ### A pair of points (paragraph `#zero`) -/

/-- **The boundary test for a segment.** For distinct points `x ≠ y` of a real inner product
space, the direction `u = ‖y - x‖⁻¹ • (y - x)` is a unit vector, and the linear coordinate
`⟨·, u⟩` changes by `⟨y - x, u⟩ = ‖y - x‖` from `x` to `y`. This is the value of the boundary
`δ_y - δ_x` on that coordinate; the cutoff and the mass bound on the page are not
formalized here. -/
theorem segment_test {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
    (hxy : x ≠ y) :
    ‖‖y - x‖⁻¹ • (y - x)‖ = 1 ∧ inner ℝ (y - x) (‖y - x‖⁻¹ • (y - x)) = ‖y - x‖ := by
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hn : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  refine ⟨norm_smul_inv_norm hne, ?_⟩
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hn,
    one_mul]

end RicciFlow.MeasureTheory.TwoWireFillings
