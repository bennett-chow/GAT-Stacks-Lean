/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Three test cases for the separation function of mean curvature flow

Source: Differential Geometry Stacks Project, mean curvature flow, singularities,
`separation-function/examples.html` (sections `#calculate`, `#extinction`, `#drop`,
`#radial-tangency`).

**Sphere above a plane (`#calculate`).** Let a round `n`-sphere of radius `R` shrink by mean
curvature flow, `R' = -n / R`, and let `q` be the foot of its centre on a stationary plane at
height `h > 0`. For a point `x` of the plane put `ρ = |x - q|` and `l = √(ρ² + h²)`, the distance
from `x` to the centre, and `c = h / l`, `b² = 1 - c²`. The separation is `s = l - R > 0`.
We check the radial derivatives `l' = ρ / l`, `(ρ / l)' = h² / l³`, hence `|∇l|² = b²` and
`Δl = (n - b²) / l`, where `Δ` on the plane is computed by the radial formula
`f'' + (n - 1) f' / ρ` (that formula is the input; it is not proved here). Then
`□ log s = (∂ₜ - Δ) log s = n / (R l) + b² / (l s) + b² / s²`, and since
`b² - 2c(1 - c) = (1 - c)²` the heat operator is at least the angle bound `2c(1 - c) / s²`.

**Extinction (`#extinction`).** With `R(t) = √(-2 n t)` for `t < 0`, the drop of `log s` at
time `t = -h₀` is at least `√(2 n h₀) / l`, a square root of the elapsed time. Hence no function
differentiable at `t = 0` that touches `log s` at `t = 0` can stay below it from the left.

**A curve on which the separation drops (`#drop`, `#radial-tangency`).** The polar curve
`r(θ) = u - (4/3) u³ + (4/5) u⁵` with `u = sin θ` has `dr/dθ = cos θ (1 - 2 sin² θ)²`. Its
points `A = X(π/4) = (4/15, 4/15)` and `B = X(π/2) = (0, 7/15)` satisfy
`|B - A| = 1/3` (arithmetic, not stated here), and
`r'(π/4) = 0`, so `A` is a radial tangency. For the centre `p = X(π - ε)`, `0 < ε ≤ 2/25`, the
point `A` is strictly closer to `p` than `B` and the squared distance to `p` is decreasing at
`θ = π/4` (its derivative `-2 p · X'(π/4)` is negative; we prove the sign of `p · X'(π/4)` and the
value of `X'(π/4)`, the chain-rule step itself is not stated here).
-/

namespace RicciFlow.MeanCurvatureFlow.SeparationExamples

/-- The polar radius `r(θ) = u - (4/3) u³ + (4/5) u⁵`, `u = sin θ`, of the page's drop curve
`X(θ) = r(θ) (cos θ, sin θ)`. As a polynomial in `u` its derivative is `(1 - 2u²)² ≥ 0`. -/
noncomputable def dropRadius (θ : ℝ) : ℝ :=
  Real.sin θ - 4 / 3 * Real.sin θ ^ 3 + 4 / 5 * Real.sin θ ^ 5

/-- The distance `l(ρ) = √(ρ² + h²)` from a point at radius `ρ` in the plane to a centre at
height `h > 0` has radial derivative `ρ / l`. The hypothesis `h > 0` keeps `ρ² + h² > 0`, where
the square root is differentiable. -/
theorem radialDist_hasDerivAt {h : ℝ} (hh : 0 < h) (ρ : ℝ) :
    HasDerivAt (fun x : ℝ => √(x ^ 2 + h ^ 2)) (ρ / √(ρ ^ 2 + h ^ 2)) ρ := by
  have hpos : 0 < ρ ^ 2 + h ^ 2 := by positivity
  have hs : 0 < √(ρ ^ 2 + h ^ 2) := Real.sqrt_pos.2 hpos
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + h ^ 2) (2 * ρ) ρ := by
    simpa using (hasDerivAt_pow 2 ρ).add_const (h ^ 2)
  convert h1.sqrt hpos.ne' using 1
  field_simp

/-- The radial derivative of `ρ / l`, `l = √(ρ² + h²)`, is `h² / l³`; this is the second radial
derivative `l''`. Uses `h > 0` so that `l > 0`. -/
theorem radialRatio_hasDerivAt {h : ℝ} (hh : 0 < h) (ρ : ℝ) :
    HasDerivAt (fun x : ℝ => x / √(x ^ 2 + h ^ 2)) (h ^ 2 / √(ρ ^ 2 + h ^ 2) ^ 3) ρ := by
  have hpos : 0 < ρ ^ 2 + h ^ 2 := by positivity
  have hl2 : √(ρ ^ 2 + h ^ 2) ^ 2 = ρ ^ 2 + h ^ 2 := Real.sq_sqrt hpos.le
  have hl : 0 < √(ρ ^ 2 + h ^ 2) := Real.sqrt_pos.2 hpos
  convert (hasDerivAt_id' ρ).div (radialDist_hasDerivAt hh ρ) hl.ne' using 1
  generalize √(ρ ^ 2 + h ^ 2) = l at hl2 hl ⊢
  have hh2 : h ^ 2 = l ^ 2 - ρ ^ 2 := by linarith
  rw [hh2]
  field_simp

/-- Gradient and Laplacian of `l = √(ρ² + h²)` on a flat `n`-plane, written with
`c = h / l`: `(ρ / l)² = 1 - c²` (so `|∇l|² = b²`) and
`l'' + (n - 1) l' / ρ = (n - b²) / l`. The left side is the radial Laplacian formula
`f'' + (n - 1) f' / ρ`, taken as input (not proved here), with `l' = ρ / l` and
`l'' = h² / l³` from the two derivative lemmas. `ρ > 0` is used to cancel `ρ`; `h > 0` gives
`l > 0`. -/
theorem radial_gradient_laplacian (n : ℕ) {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ) :
    (ρ / √(ρ ^ 2 + h ^ 2)) ^ 2 = 1 - (h / √(ρ ^ 2 + h ^ 2)) ^ 2 ∧
      h ^ 2 / √(ρ ^ 2 + h ^ 2) ^ 3 + ((n : ℝ) - 1) * (ρ / √(ρ ^ 2 + h ^ 2)) / ρ =
        ((n : ℝ) - (1 - (h / √(ρ ^ 2 + h ^ 2)) ^ 2)) / √(ρ ^ 2 + h ^ 2) := by
  have hpos : 0 < ρ ^ 2 + h ^ 2 := by positivity
  have hl2 : √(ρ ^ 2 + h ^ 2) ^ 2 = ρ ^ 2 + h ^ 2 := Real.sq_sqrt hpos.le
  have hl : 0 < √(ρ ^ 2 + h ^ 2) := Real.sqrt_pos.2 hpos
  generalize √(ρ ^ 2 + h ^ 2) = l at hl2 hl ⊢
  have hh2 : h ^ 2 = l ^ 2 - ρ ^ 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_pow, div_pow, hh2]
    field_simp
    ring
  · rw [div_pow, hh2]
    field_simp
    ring

/-- Heat operator of `log s` for a shrinking sphere over a stationary plane. With `s = l - R`,
`b² = 1 - c²`, `∂ₜ log s = n / (R s)` (from `R' = -n / R`) and `-Δ log s = -Δl / s + |∇l|² / s²`
with `Δl = (n - b²) / l`, `|∇l|² = b²`:
`n / (R s) - ((n - b²) / l) / s + b² / s² = n / (R l) + b² / (l s) + b² / s²`.
Moreover `b² - 2c(1 - c) = (1 - c)²` and the right side is at least `2c(1 - c) / s²`.
Hypotheses: `0 < R < l` gives `s > 0` and `n / (R l) ≥ 0`; `c ≤ 1` makes
`b² / (l s) + (b² - 2c(1 - c)) / s² = (1 - c)(2s + (1 - c) R) / (l s²) ≥ 0`
(in the geometry `c = h / l ∈ (0, 1]`, with `c = 1` exactly at the foot of the centre, where
`l = h`). The radial calculation of `Δl` divides by `ρ` and needs `ρ > 0`; at the foot one
differentiates `l(x) = √(h² + |x|²)` in Cartesian coordinates instead, `∂ᵢⱼ l(0) = δᵢⱼ / h`.
There the angle term vanishes but the heat operator is still `n / (R h) > 0`. -/
theorem heatLog_sphere_plane (n : ℕ) {R l c : ℝ} (hR : 0 < R) (hRl : R < l) (hc1 : c ≤ 1) :
    (n : ℝ) / (R * (l - R)) - (((n : ℝ) - (1 - c ^ 2)) / l) / (l - R) + (1 - c ^ 2) / (l - R) ^ 2
        = (n : ℝ) / (R * l) + (1 - c ^ 2) / (l * (l - R)) + (1 - c ^ 2) / (l - R) ^ 2 ∧
      (1 - c ^ 2) - 2 * c * (1 - c) = (1 - c) ^ 2 ∧
      2 * c * (1 - c) / (l - R) ^ 2 ≤
        (n : ℝ) / (R * l) + (1 - c ^ 2) / (l * (l - R)) + (1 - c ^ 2) / (l - R) ^ 2 := by
  have hs : 0 < l - R := sub_pos.2 hRl
  have hl : 0 < l := hR.trans hRl
  refine ⟨by field_simp; ring, by ring, ?_⟩
  have key : (n : ℝ) / (R * l) + (1 - c ^ 2) / (l * (l - R)) + (1 - c ^ 2) / (l - R) ^ 2
      - 2 * c * (1 - c) / (l - R) ^ 2 =
        (n : ℝ) / (R * l) + (1 - c) * (2 * (l - R) + (1 - c) * R) / (l * (l - R) ^ 2) := by
    field_simp
    ring
  have h1 : 0 ≤ (n : ℝ) / (R * l) := by positivity
  have h2 : 0 ≤ (1 - c) * (2 * (l - R) + (1 - c) * R) / (l * (l - R) ^ 2) := by
    have hc : 0 ≤ 1 - c := sub_nonneg.2 hc1
    have : 0 ≤ 2 * (l - R) + (1 - c) * R := by nlinarith
    positivity
  linarith

/-- The radius `R(t) = √(-2 n t)` of a shrinking round `n`-sphere that becomes extinct at
`t = 0` solves `R' = -n / R` for `t < 0`. (For `n = 0` both sides are `0`.) -/
theorem sqrtClock_hasDerivAt (n : ℕ) {t : ℝ} (ht : t < 0) :
    HasDerivAt (fun τ : ℝ => √(-2 * n * τ)) (-(n : ℝ) / √(-2 * n * t)) t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hasDerivAt_const t (0 : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < -2 * (n : ℝ) * t := by nlinarith
  have hs : 0 < √(-2 * (n : ℝ) * t) := Real.sqrt_pos.2 hpos
  have h1 : HasDerivAt (fun τ : ℝ => -2 * (n : ℝ) * τ) (-2 * n) t := by
    simpa using (hasDerivAt_id' t).const_mul (-2 * (n : ℝ))
  convert h1.sqrt hpos.ne' using 1
  field_simp

/-- Logarithmic drop: if `0 < l` and `a < l` then `log l - log (l - a) ≥ a / l`, i.e.
`-log (1 - y) ≥ y` with `y = a / l`. With `a = √(2 n h₀)` this is the drop of `log s` over the
last `h₀` units of time before extinction. -/
theorem log_sub_log_sub_ge {l a : ℝ} (hl : 0 < l) (ha : a < l) :
    a / l ≤ Real.log l - Real.log (l - a) := by
  have hla : 0 < l - a := sub_pos.2 ha
  have h := Real.log_le_sub_one_of_pos (div_pos hla hl)
  rw [Real.log_div hla.ne' hl.ne'] at h
  have h' : (l - a) / l - 1 = -(a / l) := by field_simp; ring
  linarith

/-- No smooth lower test at extinction. For `n ≥ 1` and `l > 0` there is no `φ`
differentiable at `0` with `φ 0 = log l` and `φ t ≤ log (l - √(-2 n t))` for all `t < 0` near
`0`. Proof idea: differentiability gives `φ t ≥ log l - K |t|`, while
`log l - log (l - √(2 n |t|)) ≥ √(2 n |t|) / l`; together `2 n ≤ K² l² |t|`, false for small
`|t|`. `n > 0` makes the clock a genuine square root, and `l > 0` makes `log` increasing there. -/
theorem no_differentiable_lower_test {n : ℕ} (hn : 0 < n) {l : ℝ} (hl : 0 < l) :
    ¬ ∃ φ : ℝ → ℝ, DifferentiableAt ℝ φ 0 ∧ φ 0 = Real.log l ∧
      ∀ᶠ t in nhdsWithin 0 (Set.Iio 0), φ t ≤ Real.log (l - √(-2 * n * t)) := by
  rintro ⟨φ, hφd, hφ0, hev⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := hφd.hasDerivAt.isLittleO.def one_pos
  set d := deriv φ 0
  set K := |d| + 1 with hK_def
  have hK : 0 < K := by positivity
  set δ := (n : ℝ) / (l ^ 2 * K ^ 2) with hδ_def
  have hδ : 0 < δ := by positivity
  have hδ' : 0 < l ^ 2 / (2 * n) := by positivity
  have e1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), -δ < t :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
  have e2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), -(l ^ 2 / (2 * n)) < t :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
  have e3 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), t < 0 := self_mem_nhdsWithin
  obtain ⟨t, h1, h2, h3, h4, h5⟩ :=
    (hev.and ((hb.filter_mono nhdsWithin_le_nhds).and (e1.and (e2.and e3)))).exists
  simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs, one_mul] at h2
  set u := -t with hu
  have hu0 : 0 < u := by linarith
  have hut : |t| = u := by rw [abs_of_neg h5]
  -- lower bound for the test from differentiability
  have hlow : Real.log l - K * u ≤ φ t := by
    have h6 := neg_abs_le (φ t - φ 0 - t * d)
    have h7 : -(|d| * u) ≤ t * d := by
      have := neg_abs_le (t * d)
      rw [abs_mul, hut, mul_comm] at this
      exact this
    rw [hut] at h2
    rw [hK_def, ← hφ0]
    nlinarith
  -- upper bound from the clock
  set a := √(-2 * (n : ℝ) * t) with ha_def
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 2 * n * u := by
    rw [ha_def, Real.sq_sqrt (by nlinarith)]
    ring
  have hal : a < l := by
    rw [ha_def, Real.sqrt_lt' hl]
    have : -(2 * (n : ℝ) * t) < l ^ 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 (neg_lt.1 h4)
      nlinarith
    linarith
  have hup := log_sub_log_sub_ge hl hal
  have hau : a / l ≤ K * u := by linarith
  have hau' : a ≤ K * l * u := by
    rw [div_le_iff₀ hl] at hau
    linarith
  have hsq : 2 * n * u ≤ (K * l * u) ^ 2 := by
    rw [← ha2]
    exact pow_le_pow_left₀ ha0 hau' 2
  have hlin : 2 * (n : ℝ) ≤ K ^ 2 * l ^ 2 * u := by
    have : u * (2 * n) ≤ u * (K ^ 2 * l ^ 2 * u) := by nlinarith
    exact le_of_mul_le_mul_left this hu0
  have huδ : u < δ := by linarith
  have : K ^ 2 * l ^ 2 * u < n := by
    rw [hδ_def, lt_div_iff₀ (by positivity)] at huδ
    nlinarith
  linarith

/-- `dr/dθ = cos θ (1 - 2 sin² θ)²` for the drop curve: `d/du (u - (4/3)u³ + (4/5)u⁵) =
1 - 4u² + 4u⁴ = (1 - 2u²)²`, times `du/dθ = cos θ`. -/
theorem dropRadius_hasDerivAt (θ : ℝ) :
    HasDerivAt dropRadius (Real.cos θ * (1 - 2 * Real.sin θ ^ 2) ^ 2) θ := by
  have hs := Real.hasDerivAt_sin θ
  have h := (hs.sub ((hs.pow 3).const_mul (4 / 3 : ℝ))).add ((hs.pow 5).const_mul (4 / 5 : ℝ))
  convert h using 1
  · ext x
    simp only [dropRadius, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  · norm_num
    ring

/-- The drop curve's radius is at most `7/15`, attained at `θ = π/2`. Proof:
`15 (7/15 - r) = (1 - u)(12 (u² + u/2 - 1/2)² + (u - 1)² + 3)` with `u = sin θ ≤ 1`. -/
theorem dropRadius_le (θ : ℝ) : dropRadius θ ≤ 7 / 15 ∧ dropRadius (Real.pi / 2) = 7 / 15 := by
  refine ⟨?_, ?_⟩
  · have hu1 := Real.sin_le_one θ
    have hu2 := Real.neg_one_le_sin θ
    unfold dropRadius
    have h1 : 0 ≤ 1 - Real.sin θ := by linarith
    nlinarith [mul_nonneg h1 (sq_nonneg (Real.sin θ ^ 2 + Real.sin θ / 2 - 1 / 2)),
      mul_nonneg h1 (sq_nonneg (Real.sin θ - 1))]
  · simp only [dropRadius, Real.sin_pi_div_two]
    norm_num

/-- The drop curve is symmetric under `θ ↦ π - θ`, since `sin (π - θ) = sin θ`. -/
theorem dropRadius_pi_sub (θ : ℝ) : dropRadius (Real.pi - θ) = dropRadius θ := by
  simp only [dropRadius, Real.sin_pi_sub]

/-- `|r(θ)| ≤ |θ|`: `r = u q` with `q = 1 - (4/3)u² + (4/5)u⁴ ∈ [0, 1]` for `u² ≤ 1`, and
`|sin θ| ≤ |θ|`. So `X(π - ε) → 0` as `ε → 0`. -/
theorem abs_dropRadius_le (θ : ℝ) : |dropRadius θ| ≤ |θ| := by
  have hu1 := Real.sin_sq_le_one θ
  have hq0 : 0 ≤ 1 - 4 / 3 * Real.sin θ ^ 2 + 4 / 5 * Real.sin θ ^ 4 := by
    nlinarith [sq_nonneg (Real.sin θ ^ 2 - 5 / 6)]
  have hq1 : 1 - 4 / 3 * Real.sin θ ^ 2 + 4 / 5 * Real.sin θ ^ 4 ≤ 1 := by
    nlinarith [sq_nonneg (Real.sin θ)]
  have hr : dropRadius θ =
      Real.sin θ * (1 - 4 / 3 * Real.sin θ ^ 2 + 4 / 5 * Real.sin θ ^ 4) := by
    unfold dropRadius
    ring
  rw [hr, abs_mul, abs_of_nonneg hq0]
  calc |Real.sin θ| * (1 - 4 / 3 * Real.sin θ ^ 2 + 4 / 5 * Real.sin θ ^ 4)
      ≤ |Real.sin θ| := mul_le_of_le_one_right (abs_nonneg _) hq1
    _ ≤ |θ| := Real.abs_sin_le_abs

/-- The radial tangency point. `r(π/4) = 4√2/15`, so `A = X(π/4) = (4/15, 4/15)`, and
`X'(π/4) = (-4/15, 4/15)`, because `r'(π/4) = 0`; hence `A · X'(π/4) = 0`. -/
theorem dropCurve_quarter :
    dropRadius (Real.pi / 4) = 4 * √2 / 15 ∧
      dropRadius (Real.pi / 4) * Real.cos (Real.pi / 4) = 4 / 15 ∧
      dropRadius (Real.pi / 4) * Real.sin (Real.pi / 4) = 4 / 15 ∧
      HasDerivAt (fun θ => (dropRadius θ * Real.cos θ, dropRadius θ * Real.sin θ))
        ((-4 / 15 : ℝ), (4 / 15 : ℝ)) (Real.pi / 4) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : dropRadius (Real.pi / 4) = 4 * √2 / 15 := by
    simp only [dropRadius, Real.sin_pi_div_four]
    linear_combination (-√2 / 6 + √2 * (√2 ^ 2 + 2) / 40) * h2
  have hc : dropRadius (Real.pi / 4) * Real.cos (Real.pi / 4) = 4 / 15 := by
    rw [hr, Real.cos_pi_div_four]
    linear_combination (2 / 15) * h2
  have hs : dropRadius (Real.pi / 4) * Real.sin (Real.pi / 4) = 4 / 15 := by
    rw [hr, Real.sin_pi_div_four]
    linear_combination (2 / 15) * h2
  refine ⟨hr, hc, hs, ?_⟩
  have hd := dropRadius_hasDerivAt (Real.pi / 4)
  have hd0 : Real.cos (Real.pi / 4) * (1 - 2 * Real.sin (Real.pi / 4) ^ 2) ^ 2 = 0 := by
    rw [Real.sin_pi_div_four]
    linear_combination (Real.cos (Real.pi / 4) * (-(1 - 2 * (√2 / 2) ^ 2) / 2)) * h2
  convert (hd.mul (Real.hasDerivAt_cos _)).prodMk (hd.mul (Real.hasDerivAt_sin _)) using 1
  rw [hd0, Prod.mk.injEq]
  constructor <;> linarith

/-- The separation drops. For `0 < ε ≤ 2/25` let `p = X(π - ε)`, `A = (4/15, 4/15)` and
`B = (0, 7/15)`. Then `|B - p|² - |A - p|² ≥ 17/225 - 2ε/3 > 0`, `|A| + 2ε < 1`
(`|A| = 4√2/15`), and `p · X'(π/4) > 0` with `X'(π/4) = (-4/15, 4/15)`. The key bound is
`|B - p|² - |A - p|² = 17/225 - r(ε)(8 cos ε + 6 sin ε)/15` with `0 < r(ε) ≤ ε` and
`8 cos ε + 6 sin ε ≤ 10`. -/
theorem separation_drop {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 2 / 25) :
    17 / 225 - 2 * ε / 3 ≤
        ((0 - dropRadius (Real.pi - ε) * Real.cos (Real.pi - ε)) ^ 2 +
            (7 / 15 - dropRadius (Real.pi - ε) * Real.sin (Real.pi - ε)) ^ 2) -
          ((4 / 15 - dropRadius (Real.pi - ε) * Real.cos (Real.pi - ε)) ^ 2 +
            (4 / 15 - dropRadius (Real.pi - ε) * Real.sin (Real.pi - ε)) ^ 2) ∧
      0 < 17 / 225 - 2 * ε / 3 ∧
      4 * √2 / 15 + 2 * ε < 1 ∧
      0 < dropRadius (Real.pi - ε) * Real.cos (Real.pi - ε) * (-4 / 15) +
        dropRadius (Real.pi - ε) * Real.sin (Real.pi - ε) * (4 / 15) := by
  rw [dropRadius_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub]
  have hpi := Real.two_le_pi
  have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hcs := Real.cos_sq_add_sin_sq ε
  have hq : 0 < 1 - 4 / 3 * Real.sin ε ^ 2 + 4 / 5 * Real.sin ε ^ 4 := by
    nlinarith [sq_nonneg (Real.sin ε ^ 2 - 5 / 6)]
  have hr0 : 0 < dropRadius ε := by
    have : dropRadius ε = Real.sin ε * (1 - 4 / 3 * Real.sin ε ^ 2 + 4 / 5 * Real.sin ε ^ 4) := by
      unfold dropRadius
      ring
    rw [this]
    positivity
  have hrε : dropRadius ε ≤ ε := by
    have := abs_dropRadius_le ε
    rwa [abs_of_pos hr0, abs_of_pos hε0] at this
  have hlin : 8 * Real.cos ε + 6 * Real.sin ε ≤ 10 := by
    nlinarith [sq_nonneg (6 * Real.cos ε - 8 * Real.sin ε)]
  have hprod : dropRadius ε * (8 * Real.cos ε + 6 * Real.sin ε) ≤ ε * 10 := by
    calc dropRadius ε * (8 * Real.cos ε + 6 * Real.sin ε)
        ≤ ε * (8 * Real.cos ε + 6 * Real.sin ε) :=
          mul_le_mul_of_nonneg_right hrε (by positivity)
      _ ≤ ε * 10 := mul_le_mul_of_nonneg_left hlin hε0.le
  have h2 : √2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  refine ⟨by nlinarith, by linarith, by linarith, ?_⟩
  nlinarith [mul_pos hr0 hc, mul_pos hr0 hs]

end RicciFlow.MeanCurvatureFlow.SeparationExamples
