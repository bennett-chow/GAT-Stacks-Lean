/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # A distance cutoff on the unit circle

Source: Differential Geometry Stacks Project, Foundations, *Distance cutoffs*,
`/threetheorems/foundations/distance-cutoffs/#circle-check` (the test case) and
`#weak-gradient` (the energy formula).

Fix a scale `h > 0` and the piecewise linear profile
`c_h(ρ) = max 0 (min 1 (2 - 2ρ/h))`: it equals `1` for `ρ ≤ h/2`, falls with slope `-2/h`
on `[h/2, h]` and equals `0` for `ρ ≥ h`. On the unit circle, written in the angle coordinate
`x ∈ [-π, π]` with base point `p` at `x = 0`, the distance to `p` is `r(x) = |x|`, and the
distance cutoff is `φ(x) = c_h(|x|)`. The arc length of the open ball of radius `s` about `p`
is `V(s) = min (2s) (2π)`.

We prove, with `g` the candidate weak derivative (`-(2/h) sign x` on `h/2 < |x| < h`, else `0`):

* `cutoff_lipschitz`: `φ` is `2/h`-Lipschitz on the line.
* `hasDerivAt_cutoff`: `φ' = g` at every `x` with `|x| ∉ {h/2, h}`.
* `integral_slope_sq`: if `h/2 < π < h` then `∫_{-π}^{π} g² = (4/h²)(V(h) - V(h/2))`, and
  `V(h) - V(h/2) = 2π - h`.
* `integral_cutoff_mul_deriv`: if `h/2 < π < h` and `ψ` is `C¹` with `ψ(-π) = ψ(π)`
  (a `C¹` function on the circle read in the angle coordinate, up to the matching of `ψ'`,
  which is not needed), then `∫_{-π}^{π} φ ψ' = -∫_{-π}^{π} g ψ`. The end terms
  `φ(π)ψ(π) - φ(-π)ψ(-π)` cancel because `φ` is even and `ψ(-π) = ψ(π)`.
* `cutoff_corner`: at the antipode `x = ±π` the one-sided slopes are `-2/h` (from inside
  `x ≤ π`) and `+2/h` (from inside `x ≥ -π`), so on the circle `φ` has a corner there.

The regime `h/2 < π < h` is the one in which the ball of radius `h` covers the circle while
the ball of radius `h/2` does not. The circle itself is not constructed here: everything is
stated in the angle coordinate on `ℝ`. The passage's general weak-gradient theorem on a
Riemannian manifold is not proved here.
-/

namespace RicciFlow.Analysis.CircleCutoff

open Set MeasureTheory
open scoped Real Interval

/-- The cutoff profile `c_h(ρ) = max 0 (min 1 (2 - 2ρ/h))`: equal to `1` for `ρ ≤ h/2`,
linear with slope `-2/h` on `[h/2, h]`, and `0` for `ρ ≥ h` (when `h > 0`). -/
noncomputable def profile (h ρ : ℝ) : ℝ := max 0 (min 1 (2 - 2 * ρ / h))

/-- The distance cutoff on the unit circle in the angle coordinate: `φ(x) = c_h(|x|)`, where
`|x|` is the distance from the angle `x ∈ [-π, π]` to the base point `x = 0`. -/
noncomputable def cutoff (h x : ℝ) : ℝ := profile h |x|

/-- The candidate (weak) derivative of `cutoff h`: `-(2/h) · sign x` on the annulus
`h/2 < |x| < h` and `0` elsewhere. Its sign is negative for `x > 0` and positive for
`x < 0`, since `φ` decreases away from the base point. -/
noncomputable def slope (h x : ℝ) : ℝ :=
  if h / 2 < |x| ∧ |x| < h then -(2 / h) * (SignType.sign x : ℝ) else 0

/-- `V(s) = min (2s) (2π)`: the arc length of the open ball of radius `s ≥ 0` about a point
of the unit circle (the whole circle, of length `2π`, once `s > π`). -/
noncomputable def ballLength (s : ℝ) : ℝ := min (2 * s) (2 * π)

/-- On the inner disc `ρ ≤ h/2` the profile is `1`. -/
theorem profile_of_le {h ρ : ℝ} (hh : 0 < h) (hρ : ρ ≤ h / 2) : profile h ρ = 1 := by
  have : 2 * ρ / h ≤ 1 := by rw [div_le_one hh]; linarith
  rw [profile, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Outside the ball, `ρ ≥ h`, the profile is `0`. -/
theorem profile_of_ge {h ρ : ℝ} (hh : 0 < h) (hρ : h ≤ ρ) : profile h ρ = 0 := by
  have : 2 ≤ 2 * ρ / h := by rw [le_div_iff₀ hh]; linarith
  rw [profile, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- On the annulus `h/2 ≤ ρ ≤ h` the profile is the affine function `2 - 2ρ/h`. -/
theorem profile_of_mem {h ρ : ℝ} (hh : 0 < h) (h₁ : h / 2 ≤ ρ) (h₂ : ρ ≤ h) :
    profile h ρ = 2 - 2 * ρ / h := by
  have k₁ : 1 ≤ 2 * ρ / h := by rw [le_div_iff₀ hh]; linarith
  have k₂ : 2 * ρ / h ≤ 2 := by rw [div_le_iff₀ hh]; linarith
  rw [profile, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- **Lipschitz bound.** For `h > 0` the cutoff `φ = c_h ∘ |·|` is `2/h`-Lipschitz: the
truncations `max 0` and `min 1` are `1`-Lipschitz, the affine part has slope `2/h`, and the
distance `|x|` is `1`-Lipschitz (`||x| - |y|| ≤ |x - y|`). -/
theorem cutoff_lipschitz {h : ℝ} (hh : 0 < h) :
    LipschitzWith (Real.toNNReal (2 / h)) (cutoff h) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  have e : (2 - 2 * |x| / h) - (2 - 2 * |y| / h) = 2 / h * (|y| - |x|) := by ring
  calc |cutoff h x - cutoff h y|
      ≤ |min 1 (2 - 2 * |x| / h) - min 1 (2 - 2 * |y| / h)| := by
        simp only [cutoff, profile]
        rw [max_comm 0, max_comm 0]
        exact abs_max_sub_max_le_abs _ _ _
    _ ≤ |(2 - 2 * |x| / h) - (2 - 2 * |y| / h)| := by
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    _ = 2 / h * |(|y| - |x|)| := by
        rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / h)]
    _ ≤ 2 / h * |x - y| := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [abs_sub_comm x y]
        exact abs_abs_sub_abs_le_abs_sub y x

/-- **Pointwise derivative.** For `h > 0` and `|x| ∉ {h/2, h}`, `φ` is differentiable at `x`
with derivative `slope h x`. Near `|x| < h/2` (including the base point `x = 0`) `φ ≡ 1`;
near `|x| > h` `φ ≡ 0`; on the open annulus `φ = 2 - 2|x|/h` and `|·|' = sign x` (here
`x ≠ 0` because `|x| > h/2 > 0`). -/
theorem hasDerivAt_cutoff {h x : ℝ} (hh : 0 < h) (hx₁ : |x| ≠ h / 2) (hx₂ : |x| ≠ h) :
    HasDerivAt (cutoff h) (slope h x) x := by
  rcases hx₁.lt_or_gt with hlt | hgt
  · have hs : slope h x = 0 := by
      rw [slope, ite_eq_right fun hc => absurd hc.1 (not_lt.mpr hlt.le)]
    have hev : cutoff h =ᶠ[nhds x] fun _ => 1 := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hlt]
        with y hy
      exact profile_of_le hh hy.le
    rw [hs]
    exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev
  · rcases hx₂.lt_or_gt with hlt2 | hgt2
    · have hx0 : x ≠ 0 := by
        rintro rfl
        rw [abs_zero] at hgt
        linarith
      have hs : slope h x = -(2 / h) * (SignType.sign x : ℝ) := ite_eq_left ⟨hgt, hlt2⟩
      have hev : cutoff h =ᶠ[nhds x] fun y => 2 - 2 * |y| / h := by
        filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hlt2,
          continuousAt_const.eventually_lt continuous_abs.continuousAt hgt] with y hy₁ hy₂
        exact profile_of_mem hh hy₂.le hy₁.le
      have hd : HasDerivAt (fun y => 2 - 2 * |y| / h) (-(2 / h) * (SignType.sign x : ℝ)) x := by
        have := (((hasDerivAt_abs hx0).const_mul 2).div_const h).const_sub 2
        convert this using 1
        ring
      rw [hs]
      exact hd.congr_of_eventuallyEq hev
    · have hs : slope h x = 0 := by
        rw [slope, ite_eq_right fun hc => absurd hc.2 (not_lt.mpr hgt2.le)]
      have hev : cutoff h =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt hgt2]
          with y hy
        exact profile_of_ge hh hy.le
      rw [hs]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

/-- Interval integrals over `[a, b]` only see the open interval: functions that agree on
`Ioo a b` have the same integral. -/
theorem integral_congr_Ioo {f F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : EqOn f F (Ioo a b)) :
    ∫ x in a..b, f x = ∫ x in a..b, F x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hf]

/-- Interval integrability on `[a, b]` passes to a function agreeing on `Ioo a b`. -/
theorem intervalIntegrable_congr_Ioo {f F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : IntervalIntegrable F volume a b) (hf : EqOn f F (Ioo a b)) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (f := F) hab] at hF
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (f := f) hab]
  exact hF.congr_fun hf.symm measurableSet_Ioo

/-- On `(-π, -h/2)` (inside `|x| < h` because `π < h`) the slope is `+2/h`. -/
theorem slope_left {h x : ℝ} (h₂ : π < h) (hx : x ∈ Ioo (-π) (-(h / 2))) :
    slope h x = 2 / h := by
  have hx0 : x < 0 := by linarith [hx.2, (by linarith [Real.pi_pos] : 0 < h)]
  rw [slope, abs_of_neg hx0, ite_eq_left ⟨by linarith [hx.2], by linarith [hx.1]⟩, sign_neg hx0]
  simp

/-- On `(-h/2, h/2)` the slope is `0`. -/
theorem slope_mid {h x : ℝ} (hx : x ∈ Ioo (-(h / 2)) (h / 2)) : slope h x = 0 := by
  have : |x| < h / 2 := abs_lt.mpr hx
  rw [slope, ite_eq_right fun hc => absurd hc.1 (not_lt.mpr this.le)]

/-- On `(h/2, π)` (inside `|x| < h` because `π < h`) the slope is `-2/h`. -/
theorem slope_right {h x : ℝ} (h₂ : π < h) (hx : x ∈ Ioo (h / 2) π) :
    slope h x = -(2 / h) := by
  have hx0 : 0 < x := by linarith [hx.1, (by linarith [Real.pi_pos] : 0 < h)]
  rw [slope, abs_of_pos hx0, ite_eq_left ⟨hx.1, by linarith [hx.2]⟩, sign_pos hx0]
  simp

/-- **Energy of the cutoff on the circle.** If `h/2 < π < h`, then
`∫_{-π}^{π} g² = (4/h²)(V(h) - V(h/2))` and `V(h) - V(h/2) = 2π - h`. Here `V(h) = 2π` uses
`π < h` and `V(h/2) = h` uses `h/2 < π`; the integrand `g² = 4/h²` on the two arcs
`h/2 < |x| < π` of total length `2π - h`, and `g = 0` on `|x| < h/2`. -/
theorem integral_slope_sq {h : ℝ} (h₁ : h / 2 < π) (h₂ : π < h) :
    (∫ x in (-π)..π, slope h x ^ 2) = 4 / h ^ 2 * (ballLength h - ballLength (h / 2)) ∧
      ballLength h - ballLength (h / 2) = 2 * π - h := by
  have hh : 0 < h := by linarith [Real.pi_pos]
  have hV : ballLength h - ballLength (h / 2) = 2 * π - h := by
    rw [ballLength, ballLength, min_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  refine ⟨?_, hV⟩
  have hab : -π ≤ -(h / 2) := by linarith
  have hbc : -(h / 2) ≤ h / 2 := by linarith
  have e₁ : EqOn (fun x => slope h x ^ 2) (fun _ => (2 / h) ^ 2) (Ioo (-π) (-(h / 2))) :=
    fun x hx => by simp only [slope_left h₂ hx]
  have e₂ : EqOn (fun x => slope h x ^ 2) (fun _ => (0 : ℝ) ^ 2) (Ioo (-(h / 2)) (h / 2)) :=
    fun x hx => by simp only [slope_mid hx]
  have e₃ : EqOn (fun x => slope h x ^ 2) (fun _ => (-(2 / h)) ^ 2) (Ioo (h / 2) π) :=
    fun x hx => by simp only [slope_right h₂ hx]
  have i₁ := intervalIntegrable_congr_Ioo hab intervalIntegrable_const e₁
  have i₂ := intervalIntegrable_congr_Ioo hbc intervalIntegrable_const e₂
  have i₃ := intervalIntegrable_congr_Ioo h₁.le intervalIntegrable_const e₃
  rw [hV, ← intervalIntegral.integral_add_adjacent_intervals (i₁.trans i₂) i₃,
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, integral_congr_Ioo hab e₁,
    integral_congr_Ioo hbc e₂, integral_congr_Ioo h₁.le e₃]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- **Weak derivative on the circle** (the passage's `#circle-check`). If `h/2 < π < h`,
`ψ` is `C¹` and `ψ(-π) = ψ(π)`, then `∫_{-π}^{π} φ ψ' = -∫_{-π}^{π} g ψ`.
Proof: split `[-π, π]` at `∓h/2` and integrate by parts on each piece, where `φ` is
`2 + 2x/h`, `1`, `2 - 2x/h` respectively (the outer formulas use `π < h`, the splitting uses
`h/2 < π`). The interior boundary terms cancel since `φ(±h/2) = 1` from both sides; the end
terms cancel since `φ(-π) = φ(π) = 2 - 2π/h` and `ψ(-π) = ψ(π)`. -/
theorem integral_cutoff_mul_deriv {h : ℝ} (h₁ : h / 2 < π) (h₂ : π < h) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hper : ψ (-π) = ψ π) :
    (∫ x in (-π)..π, cutoff h x * deriv ψ x) = -∫ x in (-π)..π, slope h x * ψ x := by
  have hh : 0 < h := by linarith [Real.pi_pos]
  have hab : -π ≤ -(h / 2) := by linarith
  have hbc : -(h / 2) ≤ h / 2 := by linarith
  have hcd : h / 2 ≤ π := h₁.le
  have hψd : ∀ x, HasDerivAt ψ (deriv ψ x) x :=
    fun x => ((ContDiff.differentiable hψ one_ne_zero) x).hasDerivAt
  have hψ' : Continuous (deriv ψ) := ContDiff.continuous_deriv hψ le_rfl
  have hφψ : Continuous fun x => cutoff h x * deriv ψ x :=
    (cutoff_lipschitz hh).continuous.mul hψ'
  -- cutoff on the three closed pieces
  have c₁ : EqOn (fun x => cutoff h x * deriv ψ x) (fun x => (2 + 2 / h * x) * deriv ψ x)
      [[-π, -(h / 2)]] := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x < 0 := by linarith [hx.2]
    simp only [cutoff]
    rw [abs_of_neg hx0, profile_of_mem hh (by linarith [hx.2]) (by linarith [hx.1])]
    ring
  have c₂ : EqOn (fun x => cutoff h x * deriv ψ x) (fun x => (fun _ => (1 : ℝ)) x * deriv ψ x)
      [[-(h / 2), h / 2]] := by
    intro x hx
    rw [uIcc_of_le hbc] at hx
    simp only [cutoff]
    rw [profile_of_le hh (abs_le.mpr hx)]
  have c₃ : EqOn (fun x => cutoff h x * deriv ψ x) (fun x => (2 - 2 / h * x) * deriv ψ x)
      [[h / 2, π]] := by
    intro x hx
    rw [uIcc_of_le hcd] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    simp only [cutoff]
    rw [abs_of_pos hx0, profile_of_mem hh hx.1 (by linarith [hx.2])]
    ring
  -- integration by parts on each piece
  have p₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x => 2 + 2 / h * x) (u' := fun _ => 2 / h) (v := ψ) (v' := deriv ψ)
    (a := -π) (b := -(h / 2))
    (fun x _ => by
      have := ((hasDerivAt_id' x).const_mul (2 / h)).const_add 2
      rwa [mul_one] at this)
    (fun x _ => hψd x) intervalIntegrable_const (hψ'.intervalIntegrable _ _)
  have p₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun _ => (1 : ℝ)) (u' := fun _ => 0) (v := ψ) (v' := deriv ψ)
    (a := -(h / 2)) (b := h / 2)
    (fun x _ => hasDerivAt_const x (1 : ℝ))
    (fun x _ => hψd x) intervalIntegrable_const (hψ'.intervalIntegrable _ _)
  have p₃ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x => 2 - 2 / h * x) (u' := fun _ => -(2 / h)) (v := ψ) (v' := deriv ψ)
    (a := h / 2) (b := π)
    (fun x _ => by
      have := ((hasDerivAt_id' x).const_mul (2 / h)).const_sub 2
      rwa [mul_one] at this)
    (fun x _ => hψd x) intervalIntegrable_const (hψ'.intervalIntegrable _ _)
  -- the slope on the three open pieces
  have s₁ : EqOn (fun x => slope h x * ψ x) (fun x => (fun _ => 2 / h) x * ψ x)
      (Ioo (-π) (-(h / 2))) := fun x hx => by simp only [slope_left h₂ hx]
  have s₂ : EqOn (fun x => slope h x * ψ x) (fun x => (fun _ => (0 : ℝ)) x * ψ x)
      (Ioo (-(h / 2)) (h / 2)) := fun x hx => by simp only [slope_mid hx]
  have s₃ : EqOn (fun x => slope h x * ψ x) (fun x => (fun _ => -(2 / h)) x * ψ x)
      (Ioo (h / 2) π) := fun x hx => by simp only [slope_right h₂ hx]
  have hc : ∀ k : ℝ, Continuous fun x => k * ψ x :=
    fun k => continuous_const.mul (ContDiff.continuous hψ)
  have j₁ := intervalIntegrable_congr_Ioo hab ((hc (2 / h)).intervalIntegrable _ _) s₁
  have j₂ := intervalIntegrable_congr_Ioo hbc ((hc 0).intervalIntegrable _ _) s₂
  have j₃ := intervalIntegrable_congr_Ioo hcd ((hc (-(2 / h))).intervalIntegrable _ _) s₃
  rw [← intervalIntegral.integral_add_adjacent_intervals (j₁.trans j₂) j₃,
    ← intervalIntegral.integral_add_adjacent_intervals j₁ j₂, integral_congr_Ioo hab s₁,
    integral_congr_Ioo hbc s₂, integral_congr_Ioo hcd s₃,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((hφψ.intervalIntegrable (-π) (-(h / 2))).trans
        (hφψ.intervalIntegrable (-(h / 2)) (h / 2)))
      (hφψ.intervalIntegrable (h / 2) π),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hφψ.intervalIntegrable (-π) (-(h / 2))) (hφψ.intervalIntegrable (-(h / 2)) (h / 2)),
    intervalIntegral.integral_congr c₁, intervalIntegral.integral_congr c₂,
    intervalIntegral.integral_congr c₃, p₁, p₂, p₃, hper]
  have k : 2 / h * (h / 2) = 1 := by field_simp
  linear_combination (ψ (h / 2) - ψ (-(h / 2))) * k

/-- **Corner at the antipode.** If `h/2 < π < h`, the one-sided derivative of `φ` at `x = π`
from the left (within `x ≤ π`) is `-2/h`, and at `x = -π` from the right (within `x ≥ -π`)
is `+2/h`. On the circle `x = π` and `x = -π` are the same antipodal point, so `φ` has two
different one-sided slopes there. Both follow from `hasDerivAt_cutoff`, since `|±π| = π`
lies strictly between `h/2` and `h`. -/
theorem cutoff_corner {h : ℝ} (h₁ : h / 2 < π) (h₂ : π < h) :
    HasDerivWithinAt (cutoff h) (-(2 / h)) (Iic π) π ∧
      HasDerivWithinAt (cutoff h) (2 / h) (Ici (-π)) (-π) := by
  have hh : 0 < h := by linarith [Real.pi_pos]
  have hs₁ : slope h π = -(2 / h) := by
    rw [slope, abs_of_pos Real.pi_pos, ite_eq_left ⟨h₁, h₂⟩, sign_pos Real.pi_pos]
    simp
  have hs₂ : slope h (-π) = 2 / h := by
    rw [slope, abs_neg, abs_of_pos Real.pi_pos, ite_eq_left ⟨h₁, h₂⟩,
      sign_neg (neg_lt_zero.mpr Real.pi_pos)]
    simp
  have hp : |π| = π := abs_of_pos Real.pi_pos
  have hn : |-π| = π := by rw [abs_neg, hp]
  have d₁ := hasDerivAt_cutoff (x := π) hh (by rw [hp]; exact h₁.ne') (by rw [hp]; exact h₂.ne)
  have d₂ := hasDerivAt_cutoff (x := -π) hh (by rw [hn]; exact h₁.ne') (by rw [hn]; exact h₂.ne)
  rw [hs₁] at d₁
  rw [hs₂] at d₂
  exact ⟨d₁.hasDerivWithinAt, d₂.hasDerivWithinAt⟩

end RicciFlow.Analysis.CircleCutoff
