/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Scalar core of Morrey's energy-decay argument

Source: DG Stacks, *Foundations › Least-area disks › Energy decay*
(`/threetheorems/foundations/least-area-disks/energy-decay.html`, anchors
`#circle-comparison`, `#disk-energy-multiplier`, `#interior-continuity`,
`#boundary-continuity`).

On that page an energy-minimizing disk `u` has energy `e(ρ) = E(u; B(x, ρ))` on the disk of
radius `ρ`, and a comparison with a cone over the circle of radius `ρ` gives a differential
inequality `e(ρ) ≤ C ρ e'(ρ)`. Integrating it gives the decay
`E(u; B(x, s)) ≤ (s / r) ^ β E(u; B(x, r))`, which feeds a dyadic averaging argument and gives a
Hölder modulus of continuity. This file proves the one-variable and finite-dimensional steps of
that chain. It does not prove the geometric statements themselves (the cone comparison for an
energy minimizer, the existence of good circles, or the Hölder estimate); those are not proved
here.

Main results.

* `energy_decay`: if `e` is continuous on `[s, r]` with `0 < s ≤ r`, differentiable inside, and
  `β e(ρ) ≤ ρ e'(ρ)` there, then `e(s) ≤ (s / r) ^ β e(r)`. The proof shows that
  `ρ ↦ ρ ^ (-β) e(ρ)` is monotone (`monotoneOn_rpow_neg_mul`), whose derivative is
  `ρ ^ (-β - 1) (ρ e'(ρ) - β e(ρ))` (`hasDerivAt_rpow_neg_mul`). No sign condition on `β` is
  needed. `energy_decay_of_le_mul` is the form `e ≤ C ρ e'` with `C > 0` and `β = 1 / C`.
* `sq_integral_le`: Cauchy–Schwarz on an interval,
  `(∫ₐᵇ f)² ≤ (b - a) ∫ₐᵇ f²`, for `f` continuous on `[a, b]`.
* `integral_norm_sq_le_of_eq_zero`: a Poincaré inequality on `[0, L]` for a `C¹` curve with
  `Y 0 = 0`: `∫₀ᴸ ‖Y‖² ≤ L² ∫₀ᴸ ‖Y'‖²`; with `L = 2π` this is the constant `(2π)²` of the page.
* `cone_radial_integral`, `cone_energy_le`: for the cone `v(s, θ) = s Y(θ)` over a loop, the
  Dirichlet integral `∫∫ (|∂ₛv|² + s⁻² |∂_θ v|²) s ds dθ` equals `½ ∫ (‖Y‖² + ‖Y'‖²)` and is at
  most `½ (4π² + 1) ∫₀^{2π} ‖Y'‖²` when `Y 0 = 0`.
* `long_loop_bound`: if the length `∫₀^{2π} ‖c'‖` is at least `l₀ / 2` and
  `∫₀^{2π} ‖c'‖² ≤ 2 r e'`, then `l₀² / 4 ≤ 4π r e'`.
* `dyadic_sum_le`: if `E_j ≤ 2^{-jβ} E₀` with `β > 0`, then `∑ 2 √(C₁ E_j)` converges and is at
  most `2 √(C₁ E₀) / (1 - 2^{-β/2})`.
* `volume_ball_eq_four_mul`, `volume_ball_half`, `rim_constants`, `rim_sq_integral_le`: the area
  ratio four between `B(x, r)` and `B(x, r / 2)` in the plane, the area `π δ² / 4` of
  `B(x, δ / 2)`, the bound `1 - 2δ > 3/4` for `0 < δ < 1/8`, and radial Cauchy–Schwarz on
  `[1 - 2δ, 1]`.
-/

namespace RicciFlow.Analysis.EnergyDecayHolder

open MeasureTheory Real

/-- The derivative of the rescaled energy `ρ ↦ ρ ^ (-β) e(ρ)` at a point `ρ > 0` where `e` has
derivative `e'`: it is `ρ ^ (-β - 1) (ρ e' - β e(ρ))`. Its sign is the sign of `ρ e' - β e(ρ)`,
which is what the decay argument controls. -/
theorem hasDerivAt_rpow_neg_mul {e : ℝ → ℝ} {e' β ρ : ℝ} (hρ : 0 < ρ)
    (he : HasDerivAt e e' ρ) :
    HasDerivAt (fun t => t ^ (-β) * e t) (ρ ^ (-β - 1) * (ρ * e' - β * e ρ)) ρ := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ (-β)) (-β * ρ ^ (-β - 1)) ρ :=
    Real.hasDerivAt_rpow_const (Or.inl hρ.ne')
  convert h1.mul he using 1
  have h2 : ρ ^ (-β) = ρ ^ (-β - 1) * ρ := by
    rw [← Real.rpow_add_one hρ.ne', sub_add_cancel]
  rw [h2]
  ring

/-- **Monotone rescaled energy.** Let `0 < s`, let `e` be continuous on `[s, r]` and
differentiable on `(s, r)`, and suppose `β e(ρ) ≤ ρ e'(ρ)` on `(s, r)`. Then
`ρ ↦ ρ ^ (-β) e(ρ)` is monotone on `[s, r]`. The positivity `s > 0` makes `ρ ^ (-β)` smooth and
positive on `[s, r]`; the differential inequality makes the derivative
`ρ ^ (-β - 1) (ρ e' - β e)` nonnegative. No sign condition on `β` or `e` is needed. -/
theorem monotoneOn_rpow_neg_mul {e : ℝ → ℝ} {β s r : ℝ} (hs : 0 < s)
    (hcont : ContinuousOn e (Set.Icc s r))
    (hdiff : ∀ ρ ∈ Set.Ioo s r, DifferentiableAt ℝ e ρ)
    (hineq : ∀ ρ ∈ Set.Ioo s r, β * e ρ ≤ ρ * deriv e ρ) :
    MonotoneOn (fun t => t ^ (-β) * e t) (Set.Icc s r) := by
  have hpos : ∀ t ∈ Set.Icc s r, 0 < t := fun t ht => hs.trans_le ht.1
  refine monotoneOn_of_deriv_nonneg (convex_Icc s r) ?_ ?_ ?_
  · refine ContinuousOn.mul (fun t ht => ?_) hcont
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (hpos t ht).ne')).continuousWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_rpow_neg_mul (β := β) (hs.trans ht.1)
      (hdiff t ht).hasDerivAt).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hasDerivAt_rpow_neg_mul (β := β) (hs.trans ht.1) (hdiff t ht).hasDerivAt).deriv]
    exact mul_nonneg (Real.rpow_nonneg (hs.trans ht.1).le _) (sub_nonneg.2 (hineq t ht))

/-- **Energy decay** (the page's `#disk-energy-multiplier` step, in one variable). Let
`0 < s ≤ r`, let `e` be continuous on `[s, r]` and differentiable on `(s, r)`, and suppose
`β e(ρ) ≤ ρ e'(ρ)` for `s < ρ < r`. Then `e(s) ≤ (s / r) ^ β e(r)`.

Regularity: this version assumes differentiability and the differential inequality at every
interior point. The book's multiplier argument uses less: `e` absolutely continuous on `[s, r]`
and the inequality almost everywhere. That version also holds (the weight `ρ ^ (-β)` is `C¹` on
`[s, r]`, so `ρ ^ (-β) e` is absolutely continuous with a.e. nonnegative derivative), but it is
not the statement proved here.

Here `e(ρ)` stands for the energy on the disk of radius `ρ`. The proof compares the endpoint
values of the monotone function `ρ ^ (-β) e(ρ)` (`monotoneOn_rpow_neg_mul`) and multiplies by
`s ^ β > 0`. For `β > 0` and `e ≥ 0` this is genuine decay; the statement itself holds for every
real `β`. -/
theorem energy_decay {e : ℝ → ℝ} {β s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hcont : ContinuousOn e (Set.Icc s r))
    (hdiff : ∀ ρ ∈ Set.Ioo s r, DifferentiableAt ℝ e ρ)
    (hineq : ∀ ρ ∈ Set.Ioo s r, β * e ρ ≤ ρ * deriv e ρ) :
    e s ≤ (s / r) ^ β * e r := by
  have hm : s ^ (-β) * e s ≤ r ^ (-β) * e r :=
    monotoneOn_rpow_neg_mul hs hcont hdiff hineq ⟨le_rfl, hsr⟩ ⟨hsr, le_rfl⟩ hsr
  have hr : 0 < r := hs.trans_le hsr
  have key : e s = s ^ β * (s ^ (-β) * e s) := by
    rw [← mul_assoc, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [key, Real.div_rpow hs.le hr.le, div_eq_mul_inv, ← Real.rpow_neg hr.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hs.le _)

/-- **Energy decay from `e ≤ C ρ e'`** (the form produced by `#circle-comparison`). If `C > 0`
and `e(ρ) ≤ C ρ e'(ρ)` on `(s, r)`, with the regularity of `energy_decay`, then
`e(s) ≤ (s / r) ^ (1 / C) e(r)`: dividing by `C` gives `β e ≤ ρ e'` with `β = 1 / C`. -/
theorem energy_decay_of_le_mul {e : ℝ → ℝ} {C s r : ℝ} (hC : 0 < C) (hs : 0 < s) (hsr : s ≤ r)
    (hcont : ContinuousOn e (Set.Icc s r))
    (hdiff : ∀ ρ ∈ Set.Ioo s r, DifferentiableAt ℝ e ρ)
    (hineq : ∀ ρ ∈ Set.Ioo s r, e ρ ≤ C * (ρ * deriv e ρ)) :
    e s ≤ (s / r) ^ (1 / C) * e r := by
  refine energy_decay hs hsr hcont hdiff fun ρ hρ => ?_
  rw [one_div, inv_mul_le_iff₀ hC]
  exact hineq ρ hρ

/-- **Cauchy–Schwarz on an interval.** For `a ≤ b` and `f` continuous on `[a, b]`,
`(∫ₐᵇ f)² ≤ (b - a) ∫ₐᵇ f²`. The proof expands `0 ≤ ∫ₐᵇ ((b - a) f - I)²` with
`I = ∫ₐᵇ f`, which equals `(b - a) ((b - a) ∫ f² - I²)`. -/
theorem sq_integral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  rcases hab.eq_or_lt with h | h
  · subst h
    simp
  have hi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun x => f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hnn : 0 ≤ ∫ x in a..b, ((b - a) * f x - ∫ y in a..b, f y) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have hfun : (fun x => ((b - a) * f x - ∫ y in a..b, f y) ^ 2) = fun x =>
      ((b - a) ^ 2 * f x ^ 2 - (2 * (b - a) * ∫ y in a..b, f y) * f x) +
        (∫ y in a..b, f y) ^ 2 := by
    funext x
    ring
  rw [hfun, intervalIntegral.integral_add ((hi2.const_mul _).sub (hi.const_mul _))
    intervalIntegrable_const, intervalIntegral.integral_sub (hi2.const_mul _) (hi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnn
  have hba : 0 < b - a := sub_pos.2 h
  nlinarith

/-- **Long loops** (`#circle-comparison`, scalar chaining). Let `c'` be continuous on
`[0, 2π]` (the velocity of a loop), let `l₀ ≥ 0`, and suppose the length
`l = ∫₀^{2π} ‖c'‖` satisfies `l ≥ l₀ / 2` while `∫₀^{2π} ‖c'‖² ≤ 2 r e'`. Then
`l₀² / 4 ≤ 4π r e'`. Cauchy–Schwarz (`sq_integral_le`) gives `l² ≤ 2π ∫ ‖c'‖²`. -/
theorem long_loop_bound {E : Type*} [NormedAddCommGroup E] {c' : ℝ → E} {l₀ r e' : ℝ}
    (hc' : ContinuousOn c' (Set.Icc 0 (2 * π))) (hl₀ : 0 ≤ l₀)
    (hlong : l₀ / 2 ≤ ∫ θ in (0)..2 * π, ‖c' θ‖)
    (henergy : ∫ θ in (0)..2 * π, ‖c' θ‖ ^ 2 ≤ 2 * (r * e')) :
    l₀ ^ 2 / 4 ≤ 4 * π * (r * e') := by
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have hCS := sq_integral_le hpi hc'.norm
  rw [sub_zero] at hCS
  have hl : (l₀ / 2) ^ 2 ≤ (∫ θ in (0)..2 * π, ‖c' θ‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlong 2
  have h3 := mul_le_mul_of_nonneg_left henergy hpi
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Pointwise bound for a curve vanishing at `0`.** Let `Y : ℝ → E` be continuous on
`[0, L]`, with derivative `Y'` on `(0, L)` continuous on `[0, L]`, and `Y 0 = 0`. Then for
`θ ∈ [0, L]`, `‖Y θ‖² ≤ θ ∫₀^θ ‖Y'‖²`. Since `Y θ = ∫₀^θ Y'` (here `Y 0 = 0` is used),
`‖Y θ‖ ≤ ∫₀^θ ‖Y'‖`, and Cauchy–Schwarz (`sq_integral_le`) finishes. -/
theorem norm_sq_le_of_eq_zero [CompleteSpace E] {Y Y' : ℝ → E} {L θ : ℝ}
    (hYc : ContinuousOn Y (Set.Icc 0 L)) (hY : ∀ t ∈ Set.Ioo 0 L, HasDerivAt Y (Y' t) t)
    (hY' : ContinuousOn Y' (Set.Icc 0 L)) (h0 : Y 0 = 0) (hθ : θ ∈ Set.Icc 0 L) :
    ‖Y θ‖ ^ 2 ≤ θ * ∫ t in (0)..θ, ‖Y' t‖ ^ 2 := by
  obtain ⟨hθ0, hθL⟩ := hθ
  have hsub : Set.Icc 0 θ ⊆ Set.Icc 0 L := Set.Icc_subset_Icc le_rfl hθL
  have hY'θ : ContinuousOn Y' (Set.Icc 0 θ) := hY'.mono hsub
  have hFTC : ∫ t in (0)..θ, Y' t = Y θ - Y 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ0 (hYc.mono hsub)
      (fun t ht => hY t ⟨ht.1, ht.2.trans_le hθL⟩) (hY'θ.intervalIntegrable_of_Icc hθ0)
  rw [h0, sub_zero] at hFTC
  have h1 : ‖Y θ‖ ≤ ∫ t in (0)..θ, ‖Y' t‖ := by
    rw [← hFTC]
    exact intervalIntegral.norm_integral_le_integral_norm hθ0
  have h2 := sq_integral_le hθ0 hY'θ.norm
  rw [sub_zero] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- **Poincaré inequality for a curve vanishing at `0`** (`#circle-comparison`). Let `L ≥ 0`
and `Y : ℝ → E` be continuous on `[0, L]`, with derivative `Y'` on `(0, L)` continuous on
`[0, L]`, and `Y 0 = 0`. Then `∫₀ᴸ ‖Y‖² ≤ L² ∫₀ᴸ ‖Y'‖²`. With `L = 2π` the constant is the
page's `(2π)²` (not sharp). The vanishing `Y 0 = 0` is needed: a nonzero constant curve has
`Y' = 0`. Proof: `‖Y θ‖² ≤ θ ∫₀^θ ‖Y'‖² ≤ L ∫₀ᴸ ‖Y'‖²` (`norm_sq_le_of_eq_zero`), integrated
over `[0, L]`. -/
theorem integral_norm_sq_le_of_eq_zero [CompleteSpace E] {Y Y' : ℝ → E} {L : ℝ} (hL : 0 ≤ L)
    (hYc : ContinuousOn Y (Set.Icc 0 L)) (hY : ∀ t ∈ Set.Ioo 0 L, HasDerivAt Y (Y' t) t)
    (hY' : ContinuousOn Y' (Set.Icc 0 L)) (h0 : Y 0 = 0) :
    ∫ t in (0)..L, ‖Y t‖ ^ 2 ≤ L ^ 2 * ∫ t in (0)..L, ‖Y' t‖ ^ 2 := by
  have hJ : ∀ θ ∈ Set.Icc 0 L, ‖Y θ‖ ^ 2 ≤ L * ∫ t in (0)..L, ‖Y' t‖ ^ 2 := by
    intro θ hθ
    have hmono : ∫ t in (0)..θ, ‖Y' t‖ ^ 2 ≤ ∫ t in (0)..L, ‖Y' t‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hθ.1 hθ.2
        (ae_of_all _ fun t => sq_nonneg ‖Y' t‖) ((hY'.norm.pow 2).intervalIntegrable_of_Icc hL)
    have hJnn : 0 ≤ ∫ t in (0)..θ, ‖Y' t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hθ.1 fun t _ => sq_nonneg _
    exact (norm_sq_le_of_eq_zero hYc hY hY' h0 hθ).trans (mul_le_mul hθ.2 hmono hJnn hL)
  calc ∫ t in (0)..L, ‖Y t‖ ^ 2 ≤ ∫ _ in (0)..L, L * ∫ t in (0)..L, ‖Y' t‖ ^ 2 :=
        intervalIntegral.integral_mono_on hL ((hYc.norm.pow 2).intervalIntegrable_of_Icc hL)
          intervalIntegrable_const hJ
    _ = L ^ 2 * ∫ t in (0)..L, ‖Y' t‖ ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- **Derivatives of the cone over a loop.** For the cone `v(s, θ) = s • Y θ` over a curve `Y`
with `Y'(θ)` the derivative at `θ`: the radial derivative `∂ₛv` is `Y θ` and the angular
derivative `∂_θ v` is `s • Y' θ`. -/
theorem cone_hasDerivAt {Y Y' : ℝ → E} {s θ : ℝ} (hY : HasDerivAt Y (Y' θ) θ) :
    HasDerivAt (fun t : ℝ => t • Y θ) (Y θ) s ∧
      HasDerivAt (fun φ => s • Y φ) (s • Y' θ) θ :=
  ⟨((hasDerivAt_id' s).smul_const (Y θ)).congr_deriv (one_smul ℝ _), hY.const_smul s⟩

/-- **Radial integral of the cone energy density.** In polar coordinates `(s, θ)` on the unit
disk, the energy density of the cone `v = s • y` (with angular derivative `s • y'`) is
`|∂ₛv|² + s⁻² |∂_θ v|² = ‖y‖² + ‖y'‖²`, and the area element is `s ds dθ`. Integrating in `s`
over `[0, 1]` gives `(‖y‖² + ‖y'‖²) / 2`. (In Lean `(0 ^ 2)⁻¹ = 0`; the integrand is `0` at
`s = 0` either way.) -/
theorem cone_radial_integral (y y' : E) :
    ∫ s in (0 : ℝ)..1, (‖y‖ ^ 2 + (s ^ 2)⁻¹ * ‖s • y'‖ ^ 2) * s = (‖y‖ ^ 2 + ‖y'‖ ^ 2) / 2 := by
  have h : ∀ s : ℝ, (‖y‖ ^ 2 + (s ^ 2)⁻¹ * ‖s • y'‖ ^ 2) * s = (‖y‖ ^ 2 + ‖y'‖ ^ 2) * s := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 hs), one_mul]
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- **Cone comparison energy** (`#circle-comparison`). Let `Y : ℝ → E` be continuous on
`[0, 2π]`, with derivative `Y'` on `(0, 2π)` continuous on `[0, 2π]`, and `Y 0 = 0`. The
Dirichlet integral of the cone `v(s, θ) = s • Y θ` over the unit disk,
`∫₀^{2π} ∫₀¹ (|∂ₛv|² + s⁻² |∂_θ v|²) s ds dθ`, is at most `½ (4π² + 1) ∫₀^{2π} ‖Y'‖²`.
By `cone_radial_integral` it equals `½ ∫ (‖Y‖² + ‖Y'‖²)`, and the Poincaré inequality
(`integral_norm_sq_le_of_eq_zero`, using `Y 0 = 0`) bounds `∫ ‖Y‖²` by `4π² ∫ ‖Y'‖²`.

Interpretation. The iterated integral is over the polar rectangle `[0, 1] × [0, 2π]`. It is the
integral of a map on the disk only if the loop closes, `Y(2π) = Y(0)`, which the statement does
not assume: `Y(θ) = θ` in `ℝ` satisfies the hypotheses, but `s Y` takes the values `0` and `2πs`
on the same ray. Also, the page defines energy with an extra factor `1/2`, so for a Euclidean
loop the displayed integral is `2E`; in the exponential chart a metric comparison enters too. -/
theorem cone_energy_le [CompleteSpace E] {Y Y' : ℝ → E}
    (hYc : ContinuousOn Y (Set.Icc 0 (2 * π)))
    (hY : ∀ t ∈ Set.Ioo 0 (2 * π), HasDerivAt Y (Y' t) t)
    (hY' : ContinuousOn Y' (Set.Icc 0 (2 * π))) (h0 : Y 0 = 0) :
    ∫ θ in (0)..2 * π, ∫ s in (0 : ℝ)..1, (‖Y θ‖ ^ 2 + (s ^ 2)⁻¹ * ‖s • Y' θ‖ ^ 2) * s ≤
      (4 * π ^ 2 + 1) / 2 * ∫ θ in (0)..2 * π, ‖Y' θ‖ ^ 2 := by
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have hP := integral_norm_sq_le_of_eq_zero hpi hYc hY hY' h0
  simp_rw [cone_radial_integral]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (f := fun x => ‖Y x‖ ^ 2)
    (g := fun x => ‖Y' x‖ ^ 2) ((hYc.norm.pow 2).intervalIntegrable_of_Icc hpi)
    ((hY'.norm.pow 2).intervalIntegrable_of_Icc hpi)]
  nlinarith

/-- **Dyadic sum** (`#interior-continuity`). Let `β > 0`, `C₁ ≥ 0`, and let `E_j` (the energy
on the `j`-th dyadic disk) satisfy `E_j ≤ 2^{-jβ} E₀`. Then the series `∑ⱼ 2 √(C₁ E_j)` (the
sum of the page's bounds `|m(r/2) - m(r)| ≤ 2 √(C₁ E)` on successive averages, which are not
proved here) converges, and its sum
is at most `2 √(C₁ E₀) / (1 - 2^{-β/2})`. Each term is at most `2 √(C₁ E₀) q^j` with
`q = 2^{-β/2} < 1` (using `β > 0`), and the geometric series sums to `1 / (1 - q)`. -/
theorem dyadic_sum_le {Ej : ℕ → ℝ} {β C₁ : ℝ} (hβ : 0 < β) (hC₁ : 0 ≤ C₁)
    (hdecay : ∀ j : ℕ, Ej j ≤ (2 : ℝ) ^ (-((j : ℝ) * β)) * Ej 0) :
    Summable (fun j => 2 * √(C₁ * Ej j)) ∧
      ∑' j, 2 * √(C₁ * Ej j) ≤ 2 * √(C₁ * Ej 0) / (1 - (2 : ℝ) ^ (-β / 2)) := by
  have hq0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-β / 2) := Real.rpow_nonneg (by norm_num) _
  have hq1 : (2 : ℝ) ^ (-β / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsq : ∀ j : ℕ, √((2 : ℝ) ^ (-((j : ℝ) * β))) = ((2 : ℝ) ^ (-β / 2)) ^ j := by
    intro j
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hb : ∀ j : ℕ, 2 * √(C₁ * Ej j) ≤ 2 * √(C₁ * Ej 0) * ((2 : ℝ) ^ (-β / 2)) ^ j := by
    intro j
    have h1 : √(C₁ * Ej j) ≤ √((2 : ℝ) ^ (-((j : ℝ) * β)) * (C₁ * Ej 0)) := by
      apply Real.sqrt_le_sqrt
      have := mul_le_mul_of_nonneg_left (hdecay j) hC₁
      linarith
    rw [Real.sqrt_mul (Real.rpow_nonneg (by norm_num) _), hsq] at h1
    nlinarith
  have hg : Summable fun j : ℕ => 2 * √(C₁ * Ej 0) * ((2 : ℝ) ^ (-β / 2)) ^ j :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hS : Summable (fun j => 2 * √(C₁ * Ej j)) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hb hg
  refine ⟨hS, ?_⟩
  calc ∑' j, 2 * √(C₁ * Ej j) ≤ ∑' j : ℕ, 2 * √(C₁ * Ej 0) * ((2 : ℝ) ^ (-β / 2)) ^ j :=
        Summable.tsum_le_tsum hb hS hg
    _ = 2 * √(C₁ * Ej 0) / (1 - (2 : ℝ) ^ (-β / 2)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        ring

/-- **Area ratio four** (`#interior-continuity`). In the Euclidean plane, the disk `B(x, r)`
has four times the area of `B(x, r / 2)`. (For `r ≤ 0` both disks are empty.) -/
theorem volume_ball_eq_four_mul (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    volume (Metric.ball x r) = 4 * volume (Metric.ball x (r / 2)) := by
  rw [EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_ball_fin_two]
  rcases le_or_gt 0 r with hr | hr
  · rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      show (4 : ENNReal) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · rw [ENNReal.ofReal_of_nonpos hr.le, ENNReal.ofReal_of_nonpos (show r / 2 ≤ 0 by linarith)]
    simp

/-- **Area of a small rim disk** (`#boundary-continuity`). For `δ ≥ 0`, the planar disk
`B(x, δ / 2)` has area `π δ² / 4`. -/
theorem volume_ball_half (x : EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (Metric.ball x (δ / 2)) = ENNReal.ofReal (π * δ ^ 2 / 4) := by
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **Rim annulus** (`#boundary-continuity`). For `0 < δ < 1/8` the radius `1 - 2δ` lies in
`(3/4, 1)`, so on the annulus `1 - 2δ < ρ < 1` the polar density `ρ` is between `3/4` and `1`.
-/
theorem rim_constants {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ < 1 / 8) :
    3 / 4 < 1 - 2 * δ ∧ 1 - 2 * δ < 1 :=
  ⟨by linarith, by linarith⟩

/-- **Radial Cauchy–Schwarz at the rim** (`#boundary-continuity`). For `δ ≥ 0` and `g`
continuous on `[1 - 2δ, 1]`, `(∫_{1-2δ}^1 g)² ≤ 2δ ∫_{1-2δ}^1 g²`; this is `sq_integral_le` on an
interval of length `2δ`. -/
theorem rim_sq_integral_le {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ContinuousOn g (Set.Icc (1 - 2 * δ) 1)) :
    (∫ ρ in (1 - 2 * δ)..1, g ρ) ^ 2 ≤ 2 * δ * ∫ ρ in (1 - 2 * δ)..1, g ρ ^ 2 := by
  have h := sq_integral_le (by linarith : 1 - 2 * δ ≤ 1) hg
  rwa [show (1 : ℝ) - (1 - 2 * δ) = 2 * δ by ring] at h

end RicciFlow.Analysis.EnergyDecayHolder
