/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A folded film on a round wire: three readings of area

DG Stacks, geometric measure theory, `wire.html` (`#wire-fold`, `#radial`, `#numbers`,
`#theorem`, `#calibration`, `#one-turn`).

**The folded film.** Fix a parameter `a ≥ 0` and the radial profile

  `ρ_a(s) = s (1 + a (1 − s²))`,  `0 ≤ s ≤ 1`.

The map `(s, θ) ↦ ρ_a(s) (cos θ, sin θ)` sends the unit disk into the plane; that its image is
a round disk is not proved here. Its boundary circle `s = 1` goes once around the unit wire,
since `ρ_a(1) = 1`. The radial derivative is `ρ_a′(s) = 1 + a − 3 a s²`.

* If `0 ≤ a ≤ 1/2`, then `ρ_a′ ≥ 1 − 2a ≥ 0` on `[0, 1]`, so the profile is monotone: no fold.
* If `a > 1/2`, the profile rises on `[0, s*]` and falls on `[s*, 1]`, where
  `s* = √((1 + a)/(3a)) ∈ (0, 1)` is the zero of `ρ_a′`. The film then reaches out to the
  radius `R = ρ_a(s*) = (2(1 + a)/3) s*`, with `R² = 4(1 + a)³/(27 a) > 1`, and folds back.
  The inequality `R² > 1` is the identity `4(1 + a)³ − 27 a = (2a − 1)² (a + 4)`.

**Three readings of area.** With polar area element `ρ dρ dθ = ρ ρ′ ds dθ`:

* the *signed* area `2π ∫₀¹ ρ ρ′ ds = π ρ(1)² = π` does not see the fold (`signed_area`);
* the *parametrized* area `2π ∫₀¹ |ρ ρ′| ds` equals `π (2R² − 1)` when `a > 1/2`
  (`parametrized_area_of_half_lt`) and `π` when `0 ≤ a ≤ 1/2`
  (`parametrized_area_of_le_half`); it exceeds the signed area exactly when `a > 1/2`
  (`signed_lt_parametrized_iff`). The annulus `1 < r < R` is covered twice.
* the *image* area `π R²` of the folded film is not formalized here (not proved here).

At `a = 2`: `s* = 1/√2`, `R² = 2`, so the readings are `π`, `3π` and (image) `2π`.

**Only the net turn counts.** For a differentiable angle `α` on `[0, 2π]` with integrable
derivative,

  `∫₀^{2π} cos²(α t) α′(t) dt = (α(2π) − α(0))/2 + (sin 2α(2π) − sin 2α(0))/4`,

so the integral is `π n` whenever `α(2π) − α(0) = 2π n` (`netTurn_integral`,
`netTurn_integral_of_eq_int`). Here `cos² α · α′` is the integrand `x dy` of a boundary curve
`(cos α, sin α)` traversing the unit wire; the speed and any back-and-forth motion drop out.
The identification of this integral with the signed area of a film is the page's Stokes step,
not proved here.

**Calibration, pointwise.** For `v, w ∈ ℝ³` (Lagrange's identity)

  `‖v‖² ‖w‖² − ⟪v, w⟫² = (v₀w₁ − v₁w₀)² + (v₀w₂ − v₂w₀)² + (v₁w₂ − v₂w₁)²`,

so `|dx ∧ dy (v, w)| ≤ √(‖v‖² ‖w‖² − ⟪v, w⟫²)`, the area density of
`RicciFlow.MeasureTheory.EnergyArea`, with equality exactly when the other two `2 × 2` minors
vanish (`gram_eq_sum_minors_sq`, `abs_dxdy_le_area`, `abs_dxdy_eq_area_iff`). Integrating this
over a film to get `area ≥ |signed area|` is not proved here.
-/

namespace RicciFlow.MeasureTheory.WireFold

open Real

noncomputable section

/-- The radial profile `ρ_a(s) = s (1 + a (1 − s²))` of the folded film on the unit wire.
The film is `(s, θ) ↦ ρ_a(s) (cos θ, sin θ)` for `0 ≤ s ≤ 1`; `ρ_a(0) = 0` and `ρ_a(1) = 1`. -/
def rho (a s : ℝ) : ℝ := s * (1 + a * (1 - s ^ 2))

/-- The turning point `s* = √((1 + a)/(3a))` of the profile. For `a > 0` it is the positive
zero of `ρ_a′(s) = 1 + a − 3 a s²`. It lies in the parameter interval `[0, 1]` exactly when
`a ≥ 1/2`, and in `(0, 1)` exactly in the folding range `a > 1/2`; only then is it a turning
point of the film. The definition is kept for every `a`, but is used geometrically only in that
range (outside the intended family it can still be a critical point: `a = −4` gives `1/2`). -/
def sStar (a : ℝ) : ℝ := √((1 + a) / (3 * a))

/-- The value `R² = ρ_a(s*)²` of the squared profile at `s*`. For `a ≥ 1/2` it is the squared
outer radius of the film. For `0 < a < 1/2` the point `s*` lies outside `[0, 1]` and `R²` is not
a radius of the film: at `a = 1/8`, `R² = 27/16` while `ρ_a ≤ 1` on `[0, 1]`. -/
def Rsq (a : ℝ) : ℝ := rho a (sStar a) ^ 2

end

/-- **Derivative of the profile.** `ρ_a′(s) = 1 + a − 3 a s²`, by the product rule applied to
`s · (1 + a (1 − s²))`. -/
theorem hasDerivAt_rho (a s : ℝ) : HasDerivAt (rho a) (1 + a - 3 * a * s ^ 2) s := by
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    convert hasDerivAt_pow 2 s using 1
    norm_num
  have h := (hasDerivAt_id' s).mul (((h2.const_sub 1).const_mul a).const_add 1)
  change HasDerivAt (fun s => s * (1 + a * (1 - s ^ 2))) _ s
  convert h using 1
  ring

/-- `deriv (ρ_a) s = 1 + a − 3 a s²` (from `hasDerivAt_rho`). -/
theorem deriv_rho (a s : ℝ) : deriv (rho a) s = 1 + a - 3 * a * s ^ 2 :=
  (hasDerivAt_rho a s).deriv

/-- The profile is continuous (it is differentiable everywhere). -/
theorem continuous_rho (a : ℝ) : Continuous (rho a) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_rho a s).continuousAt

/-- `ρ_a(0) = 0`: the centre of the film sits at the origin. -/
theorem rho_zero (a : ℝ) : rho a 0 = 0 := by
  simp only [rho, zero_mul]

/-- `ρ_a(1) = 1`: the boundary circle of the film is the unit wire. -/
theorem rho_one (a : ℝ) : rho a 1 = 1 := by
  simp only [rho, one_pow, sub_self, mul_zero, add_zero, mul_one]

/-- **The profile is nonnegative on `[0, 1]`** when `a ≥ 0`: both factors `s` and
`1 + a (1 − s²)` are nonnegative there, the second because `s² ≤ 1` and `a ≥ 0`. -/
theorem rho_nonneg {a s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ rho a s := by
  obtain ⟨h0, h1⟩ := hs
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have := mul_nonneg ha hs2
  exact mul_nonneg h0 (by linarith)

/-- For `0 ≤ a ≤ 1/2` and `s ∈ [0, 1]`, `ρ_a′(s) = 1 + a − 3 a s² ≥ 1 − 2a ≥ 0`: the bound
`3 a s² ≤ 3 a` uses `s² ≤ 1` and `a ≥ 0`, and `1 − 2a ≥ 0` uses `a ≤ 1/2`. -/
theorem deriv_rho_nonneg_of_le_half {a s : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ deriv (rho a) s := by
  rw [deriv_rho]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have := mul_le_mul_of_nonneg_left hs2 ha0
  linarith

/-- **No fold for `0 ≤ a ≤ 1/2`.** The profile is monotone on `[0, 1]`, since its derivative
is `≥ 1 − 2a ≥ 0` there (`deriv_rho_nonneg_of_le_half`). -/
theorem monotoneOn_rho {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) :
    MonotoneOn (rho a) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (continuous_rho a).continuousOn
    (fun s _ => (hasDerivAt_rho a s).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  exact deriv_rho_nonneg_of_le_half ha0 ha ⟨hs.1.le, hs.2.le⟩

/-- `s*² = (1 + a)/(3a)` for `a > 0`, where the radicand is positive. -/
theorem sStar_sq {a : ℝ} (ha : 0 < a) : sStar a ^ 2 = (1 + a) / (3 * a) :=
  Real.sq_sqrt (by positivity)

/-- The turning point is positive when `a > 1/2` (the radicand `(1 + a)/(3a)` is positive). -/
theorem sStar_pos {a : ℝ} (ha : 1 / 2 < a) : 0 < sStar a :=
  Real.sqrt_pos.2 (by have : 0 < a := by linarith
                      positivity)

/-- The turning point lies before the wire, `s* < 1`, when `a > 1/2`:
`(1 + a)/(3a) < 1` is `1 + a < 3a`, that is `a > 1/2`. -/
theorem sStar_lt_one {a : ℝ} (ha : 1 / 2 < a) : sStar a < 1 := by
  have ha0 : 0 < a := by linarith
  rw [sStar, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
  linarith

/-- **The film rises up to the turning point.** For `a > 1/2` the profile is strictly
increasing on `[0, s*]`: for `0 < s < s*`, `3 a s² < 3 a s*² = 1 + a`, so `ρ_a′(s) > 0`. -/
theorem strictMonoOn_rho {a : ℝ} (ha : 1 / 2 < a) :
    StrictMonoOn (rho a) (Set.Icc 0 (sStar a)) := by
  have ha0 : 0 < a := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (sStar a)) (continuous_rho a).continuousOn
    fun s hs => ?_
  rw [interior_Icc] at hs
  rw [deriv_rho]
  have h2 : s ^ 2 < sStar a ^ 2 := pow_lt_pow_left₀ hs.2 hs.1.le two_ne_zero
  rw [sStar_sq ha0, lt_div_iff₀ (by positivity)] at h2
  nlinarith

/-- **The film folds back after the turning point.** For `a > 1/2` the profile is strictly
decreasing on `[s*, 1]`: for `s* < s < 1`, `3 a s² > 3 a s*² = 1 + a`, so `ρ_a′(s) < 0`. -/
theorem strictAntiOn_rho {a : ℝ} (ha : 1 / 2 < a) :
    StrictAntiOn (rho a) (Set.Icc (sStar a) 1) := by
  have ha0 : 0 < a := by linarith
  refine strictAntiOn_of_deriv_neg (convex_Icc (sStar a) 1) (continuous_rho a).continuousOn
    fun s hs => ?_
  rw [interior_Icc] at hs
  rw [deriv_rho]
  have h2 : sStar a ^ 2 < s ^ 2 := pow_lt_pow_left₀ hs.1 (sStar_pos ha).le two_ne_zero
  rw [sStar_sq ha0, div_lt_iff₀ (by positivity)] at h2
  nlinarith

/-- **Value at the critical point.** `ρ_a(s*) = (2(1 + a)/3) s*` for `a > 0`: substitute
`a s*² = (1 + a)/3` into `ρ_a(s*) = s* (1 + a − a s*²)`. This is the outer radius of the film
only for `a ≥ 1/2`, when `s* ∈ [0, 1]`. -/
theorem rho_sStar {a : ℝ} (ha : 0 < a) : rho a (sStar a) = 2 * (1 + a) / 3 * sStar a := by
  have h := sStar_sq ha
  have h3 : a * sStar a ^ 2 = (1 + a) / 3 := by
    rw [h]
    field_simp
  calc rho a (sStar a) = sStar a * (1 + a - a * sStar a ^ 2) := by
        simp only [rho]
        ring
    _ = 2 * (1 + a) / 3 * sStar a := by
        rw [h3]
        ring

/-- **Squared value at the critical point.**
`R² = ρ_a(s*)² = (4(1 + a)²/9) · (1 + a)/(3a) = 4(1 + a)³/(27a)` for `a > 0`. It is the squared
outer radius of the film only for `a ≥ 1/2`. -/
theorem Rsq_eq {a : ℝ} (ha : 0 < a) : Rsq a = 4 * (1 + a) ^ 3 / (27 * a) := by
  rw [Rsq, rho_sStar ha, mul_pow, sStar_sq ha]
  field_simp
  ring

/-- **The fold reaches beyond the wire.** `R² > 1` for `a > 1/2`, because
`4(1 + a)³ − 27a = (2a − 1)² (a + 4) > 0`. -/
theorem one_lt_Rsq {a : ℝ} (ha : 1 / 2 < a) : 1 < Rsq a := by
  have ha0 : 0 < a := by linarith
  rw [Rsq_eq ha0, lt_div_iff₀ (by positivity)]
  have h : 0 < (2 * a - 1) ^ 2 * (a + 4) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  nlinarith

/-- The polar area density `s ↦ ρ_a(s) ρ_a′(s)` is continuous. -/
theorem continuous_rho_mul_deriv (a : ℝ) :
    Continuous fun s => rho a s * deriv (rho a) s := by
  have hd : deriv (rho a) = fun s => 1 + a - 3 * a * s ^ 2 := funext (deriv_rho a)
  rw [hd]
  exact (continuous_rho a).mul (by fun_prop)

/-- **Fundamental theorem of calculus for the area density.**
`∫_b^c ρ_a ρ_a′ ds = ρ_a(c)²/2 − ρ_a(b)²/2`, since `ρ²/2` is an antiderivative of `ρ ρ′`. -/
theorem integral_rho_mul_deriv (a b c : ℝ) :
    ∫ s in b..c, rho a s * deriv (rho a) s = rho a c * rho a c / 2 - rho a b * rho a b / 2 := by
  have hF : ∀ x, HasDerivAt (fun s => rho a s * rho a s / 2) (rho a x * deriv (rho a) x) x := by
    intro x
    rw [deriv_rho]
    convert ((hasDerivAt_rho a x).mul (hasDerivAt_rho a x)).div_const 2 using 1
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((continuous_rho_mul_deriv a).intervalIntegrable b c)

/-- **Signed area.** For every `a`, `2π ∫₀¹ ρ_a ρ_a′ ds = π ρ_a(1)² − π ρ_a(0)² = π`.
The signed area only sees the boundary value `ρ_a(1) = 1`, not the fold. -/
theorem signed_area (a : ℝ) : 2 * π * ∫ s in (0 : ℝ)..1, rho a s * deriv (rho a) s = π := by
  rw [integral_rho_mul_deriv, rho_zero, rho_one]
  ring

/-- **Parametrized area with a fold.** For `a > 1/2`,
`2π ∫₀¹ |ρ_a ρ_a′| ds = π (2R² − 1)`. Split at `s*`: on `[0, s*]` the integrand `ρ ρ′` is
`≥ 0` (`ρ ≥ 0`, and `ρ′ ≥ 0` because `s ≤ s*`), contributing `R²/2`; on `[s*, 1]` it is `≤ 0`
(`ρ′ ≤ 0` because `s ≥ s*`), contributing `−(1/2 − R²/2)`. -/
theorem parametrized_area_of_half_lt {a : ℝ} (ha : 1 / 2 < a) :
    2 * π * ∫ s in (0 : ℝ)..1, |rho a s * deriv (rho a) s| = π * (2 * Rsq a - 1) := by
  have ha0 : 0 < a := by linarith
  have hs0 := sStar_pos ha
  have hs1 := sStar_lt_one ha
  have hc : Continuous fun s => |rho a s * deriv (rho a) s| := (continuous_rho_mul_deriv a).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := sStar a)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ s in (0 : ℝ)..sStar a, |rho a s * deriv (rho a) s| =
      ∫ s in (0 : ℝ)..sStar a, rho a s * deriv (rho a) s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hs0.le] at hs
    refine abs_of_nonneg (mul_nonneg (rho_nonneg ha0.le ⟨hs.1, hs.2.trans hs1.le⟩) ?_)
    rw [deriv_rho]
    have h2 : s ^ 2 ≤ sStar a ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
    rw [sStar_sq ha0, le_div_iff₀ (by positivity)] at h2
    nlinarith
  have h2 : ∫ s in sStar a..1, |rho a s * deriv (rho a) s| =
      ∫ s in sStar a..1, -(rho a s * deriv (rho a) s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hs1.le] at hs
    refine abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (rho_nonneg ha0.le ⟨hs0.le.trans hs.1, hs.2⟩) ?_)
    rw [deriv_rho]
    have h3 : sStar a ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs0.le hs.1 2
    rw [sStar_sq ha0, div_le_iff₀ (by positivity)] at h3
    nlinarith
  rw [h1, h2, intervalIntegral.integral_neg, integral_rho_mul_deriv, integral_rho_mul_deriv,
    rho_zero, rho_one, Rsq]
  ring

/-- **Parametrized area without a fold.** For `0 ≤ a ≤ 1/2`, `ρ_a ρ_a′ ≥ 0` on `[0, 1]`
(`rho_nonneg`, `deriv_rho_nonneg_of_le_half`), so the absolute value changes nothing and
`2π ∫₀¹ |ρ_a ρ_a′| ds = π`, the signed area. -/
theorem parametrized_area_of_le_half {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) :
    2 * π * ∫ s in (0 : ℝ)..1, |rho a s * deriv (rho a) s| = π := by
  have h : ∫ s in (0 : ℝ)..1, |rho a s * deriv (rho a) s| =
      ∫ s in (0 : ℝ)..1, rho a s * deriv (rho a) s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact abs_of_nonneg (mul_nonneg (rho_nonneg ha0 hs) (deriv_rho_nonneg_of_le_half ha0 ha hs))
  rw [h]
  exact signed_area a

/-- **The parametrized area exceeds the signed area exactly when the film folds.** For `a ≥ 0`,
`π < 2π ∫₀¹ |ρ_a ρ_a′| ds ↔ a > 1/2`. If `a > 1/2` the left side is `π (2R² − 1) > π` since
`R² > 1`; if `a ≤ 1/2` it is `π`. -/
theorem signed_lt_parametrized_iff {a : ℝ} (ha0 : 0 ≤ a) :
    π < 2 * π * ∫ s in (0 : ℝ)..1, |rho a s * deriv (rho a) s| ↔ 1 / 2 < a := by
  constructor
  · intro h
    by_contra hle
    rw [parametrized_area_of_le_half ha0 (not_lt.1 hle)] at h
    exact lt_irrefl _ h
  · intro h
    rw [parametrized_area_of_half_lt h]
    have := one_lt_Rsq h
    nlinarith [Real.pi_pos]

/-- **Boundary integral of a turning angle.** If `α` has derivative `α′` at every point of
`[0, 2π]` and `α′` is interval integrable, then
`∫₀^{2π} cos²(α t) α′(t) dt = (α(2π) − α(0))/2 + (sin 2α(2π) − sin 2α(0))/4`.
The right side is `F(2π) − F(0)` for `F = α/2 + sin(2α)/4`, whose derivative is
`α′ (1 + cos 2α)/2 = cos²α · α′` by `cos² x = 1/2 + cos(2x)/2`. -/
theorem netTurn_integral {α α' : ℝ → ℝ}
    (hα : ∀ t ∈ Set.uIcc 0 (2 * π), HasDerivAt α (α' t) t)
    (hα' : IntervalIntegrable α' MeasureTheory.volume 0 (2 * π)) :
    ∫ t in (0 : ℝ)..(2 * π), cos (α t) ^ 2 * α' t =
      (α (2 * π) - α 0) / 2 + (sin (2 * α (2 * π)) - sin (2 * α 0)) / 4 := by
  have hF : ∀ t ∈ Set.uIcc 0 (2 * π),
      HasDerivAt (fun t => α t / 2 + sin (2 * α t) / 4) (cos (α t) ^ 2 * α' t) t := by
    intro t ht
    have h := ((hα t ht).div_const 2).add ((((hα t ht).const_mul 2).sin).div_const 4)
    convert h using 1
    rw [Real.cos_sq]
    ring
  have hαc : ContinuousOn α (Set.uIcc 0 (2 * π)) :=
    fun t ht => (hα t ht).continuousAt.continuousWithinAt
  have hcos : ContinuousOn (fun t => cos (α t) ^ 2) (Set.uIcc 0 (2 * π)) :=
    (Real.continuous_cos.comp_continuousOn hαc).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hα'.continuousOn_mul hcos)]
  ring

/-- **Only the net turn counts.** If the angle makes `n` net turns, `α(2π) − α(0) = 2π n`,
then `∫₀^{2π} cos²(α t) α′(t) dt = π n`, however `α` moves in between: the term
`(sin 2α(2π) − sin 2α(0))/4` of `netTurn_integral` vanishes because `2α(2π) = 2α(0) + 2n · 2π`. -/
theorem netTurn_integral_of_eq_int {α α' : ℝ → ℝ} (n : ℤ)
    (hα : ∀ t ∈ Set.uIcc 0 (2 * π), HasDerivAt α (α' t) t)
    (hα' : IntervalIntegrable α' MeasureTheory.volume 0 (2 * π))
    (hn : α (2 * π) - α 0 = 2 * π * n) :
    ∫ t in (0 : ℝ)..(2 * π), cos (α t) ^ 2 * α' t = π * n := by
  have h2 : 2 * α (2 * π) = 2 * α 0 + ((2 * n : ℤ) : ℝ) * (2 * π) := by
    push_cast
    linear_combination 2 * hn
  rw [netTurn_integral hα hα', h2, Real.sin_add_int_mul_two_pi, hn]
  ring

/-- **Lagrange's identity in `ℝ³`.** The Gram determinant `‖v‖² ‖w‖² − ⟪v, w⟫²` (the square of
the area density of `RicciFlow.MeasureTheory.EnergyArea`) is the sum of the squares of the
three `2 × 2` minors of the `3 × 2` matrix `(v w)`. -/
theorem gram_eq_sum_minors_sq (v w : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ v w ^ 2 =
      (v 0 * w 1 - v 1 * w 0) ^ 2 + (v 0 * w 2 - v 2 * w 0) ^ 2 +
        (v 1 * w 2 - v 2 * w 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
  ring

/-- **Pointwise calibration by `dx ∧ dy`.** For `v, w ∈ ℝ³`,
`|dx ∧ dy (v, w)| = |v₀ w₁ − v₁ w₀| ≤ √(‖v‖² ‖w‖² − ⟪v, w⟫²)`, the area density.
By `gram_eq_sum_minors_sq` the radicand is `(v₀w₁ − v₁w₀)²` plus two more squares. -/
theorem abs_dxdy_le_area (v w : EuclideanSpace ℝ (Fin 3)) :
    |v 0 * w 1 - v 1 * w 0| ≤ √(‖v‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ v w ^ 2) := by
  rw [gram_eq_sum_minors_sq]
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (v 0 * w 2 - v 2 * w 0), sq_nonneg (v 1 * w 2 - v 2 * w 1)]

/-- **Equality in the calibration.** `|dx ∧ dy (v, w)|` equals the area density exactly when the
other two minors `v₀w₂ − v₂w₀` and `v₁w₂ − v₂w₁` vanish, that is, when the parallelogram
spanned by `v` and `w` has no `dx ∧ dz` or `dy ∧ dz` component. -/
theorem abs_dxdy_eq_area_iff (v w : EuclideanSpace ℝ (Fin 3)) :
    |v 0 * w 1 - v 1 * w 0| = √(‖v‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ v w ^ 2) ↔
      v 0 * w 2 - v 2 * w 0 = 0 ∧ v 1 * w 2 - v 2 * w 1 = 0 := by
  rw [gram_eq_sum_minors_sq, ← Real.sqrt_sq_eq_abs,
    Real.sqrt_inj (sq_nonneg _) (by positivity)]
  have hx := sq_nonneg (v 0 * w 2 - v 2 * w 0)
  have hy := sq_nonneg (v 1 * w 2 - v 2 * w 1)
  constructor
  · intro h
    exact ⟨pow_eq_zero_iff two_ne_zero |>.mp (by linarith),
      pow_eq_zero_iff two_ne_zero |>.mp (by linarith)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

end RicciFlow.MeasureTheory.WireFold
