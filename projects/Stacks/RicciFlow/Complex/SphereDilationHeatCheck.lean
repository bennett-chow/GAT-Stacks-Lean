/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Heat equations for the variations of the shrinking round sphere

Source page: `foundations/kahler-ricci-flow/sphere-variation.html` ("Varying the round sphere"),
section `#flow`, the figure `#variations`, section `#heat`, section `#two-families` (with the
heading `#affine-proof`, the figure `#affine-answer`, the fold `#proof-affine-algebra` and the
figure `#compare-variations`).

**Setting.** On the unit round sphere let `h ∈ [-1, 1]` be the height. The Kähler–Ricci flow
starting from the round form `ω_*` is `c(t) ω_*` with `c(t) = 1 - 2t` for `0 ≤ t < 1/2` (the page
writes this in section `#flow` and again under `#affine-proof`; its time derivative is `c' = -2`).
Here `c t` is `roundScale t`.

For a function `f` of the height alone, the round Laplacian is
`Δ_* f = d/dh ((1 - h²) f'(h)) = (1 - h²) f'' - 2h f'` (`heightLap`, closed form
`heightLap_eq`). This is the Laplacian of the unit sphere on functions of the height only; it is
not claimed here for general functions on the sphere. Along the flow the metric at time `t` is
`c(t) g_*`, so its Laplacian is `Δ_t = c(t)⁻¹ Δ_*` (`timeLap`).

**Results proved here.**
* Eigenfunctions (`#heat`, `#affine-proof`): `Δ_* h = -2h`, `Δ_*(h²) = 2 - 6h²`, and for the
  Legendre polynomial `P(h) = (3h² - 1)/2`, `Δ_* P = -6P`; also `(1 - h²)/2 = (1 - P)/3`.
* First and second variations of the dilation path (`#variations`, `#heat`): for `t < 1/2`,
  `v = c h` satisfies `∂_t v = Δ_t v = -2h`, and `w = c (1 - h²)/2` satisfies
  `∂_t w = Δ_t w - 2h²`, with `Δ_t w = -1 + 3h²`. Moreover `w > 0` for `|h| < 1`.
* The affine path (`#affine-answer`, `#proof-affine-algebra`):
  `w_aff = (c - 1 + (c³ - c) P)/3` satisfies the same equation `∂_t w_aff = Δ_t w_aff - 2h²`
  for `t < 1/2`, starts at `w_aff(0, ·) = 0` with initial rate `(-2 - 4P)/3 = -2h²`, and factors as
  `w_aff = -(1 - c)²(c + 2)/6 - c(1 - c²)/2 · h²`. Hence `w_aff < 0` for `0 < t < 1/2` and every
  `h`; at the equator `h = 0` it equals the first term alone.
* The difference (`#affine-proof`): `w - w_aff = (1 - c³ P)/3`, and both `c³ P` and the difference
  solve the homogeneous equation `∂_t = Δ_t` (for every real `t`; at `t = 1/2` both sides vanish
  because Lean's `0⁻¹ = 0`).

**Not proved here.** The identification of `v` and `w` as the parameter derivatives of the
potential flow, the uniqueness argument that identifies `w_aff` with the second variation along
the affine initial path, and the maximum principle are written arguments on the page. The
derivatives in the dilation parameter (`ψ_r = m`, `ψ_rr = (1 - m²)/2`) are the site's
`SphereVariation.lean` (`lean/sphere-variation.html#height`, `#variations`) and are not restated.
Every time derivative below is a `HasDerivAt` statement at a fixed height `h`; every Laplacian is
the explicit one-variable operator above.
-/

namespace RicciFlow.Complex.SphereDilationHeatCheck

/-- The scale factor `c(t) = 1 - 2t` of the shrinking round sphere: the Kähler–Ricci flow from
the unit round form `ω_*` is `c(t) ω_*`. It is positive exactly for `t < 1/2` (extinction time
`1/2`), and `c' = -2`. -/
def roundScale (t : ℝ) : ℝ := 1 - 2 * t

/-- The round Laplacian on functions of the height `h` on the unit sphere:
`Δ_* f (h) = d/dh ((1 - h²) f'(h))`. For twice differentiable `f` this is
`(1 - h²) f'' - 2h f'` (`heightLap_eq`). -/
noncomputable def heightLap (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  deriv (fun x => (1 - x ^ 2) * deriv f x) h

/-- The Laplacian of the metric `c(t) g_*` at time `t` on functions of the height:
`Δ_t f = c(t)⁻¹ Δ_* f`. (At `t = 1/2` Lean's convention `0⁻¹ = 0` makes it zero.) -/
noncomputable def timeLap (t : ℝ) (f : ℝ → ℝ) (h : ℝ) : ℝ := (roundScale t)⁻¹ * heightLap f h

/-- The Legendre polynomial `P(h) = (3h² - 1)/2`, an eigenfunction of the round Laplacian with
eigenvalue `-6` (`heightLap_legendreP`). -/
noncomputable def legendreP (h : ℝ) : ℝ := (3 * h ^ 2 - 1) / 2

/-- The first variation of the dilation path at time `t` and height `h`: `v = c(t) h`. -/
def firstVar (t h : ℝ) : ℝ := roundScale t * h

/-- The second variation of the dilation path at time `t` and height `h`:
`w_ψ = c(t) (1 - h²)/2`. -/
noncomputable def secondVar (t h : ℝ) : ℝ := roundScale t * (1 - h ^ 2) / 2

/-- The second variation along the affine initial path `r ↦ r h`:
`w_aff = (c - 1 + (c³ - c) P(h))/3` with `c = c(t)`. -/
noncomputable def affineVar (t h : ℝ) : ℝ :=
  (roundScale t - 1 + (roundScale t ^ 3 - roundScale t) * legendreP h) / 3

/-- The scale factor has derivative `c' = -2` at every time. -/
theorem hasDerivAt_roundScale (t : ℝ) : HasDerivAt roundScale (-2) t := by
  exact HasDerivAt.congr_deriv
    (HasDerivAt.const_sub (1 : ℝ) ((hasDerivAt_id' t).const_mul (2 : ℝ))) (by ring)

/-- Before extinction, `t < 1/2`, the scale factor `c(t) = 1 - 2t` is positive. -/
theorem roundScale_pos {t : ℝ} (ht : t < 1 / 2) : 0 < roundScale t := by
  unfold roundScale
  linarith

/-- Closed form of the height Laplacian: if `f` has derivative `f' x` at every `x` and `f'` has
derivative `f''` at `h`, then `Δ_* f (h) = (1 - h²) f'' - 2h f'(h)`. The global hypothesis on `f`
identifies `deriv f` with `f'`; the second is the product rule at `h`. -/
theorem heightLap_eq {f f' : ℝ → ℝ} {f'' h : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : HasDerivAt f' f'' h) : heightLap f h = (1 - h ^ 2) * f'' - 2 * h * f' h := by
  have hd : deriv f = f' := funext fun x => (hf x).deriv
  have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * h)) h :=
    HasDerivAt.congr_deriv (HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_pow 2 h)) (by norm_num)
  unfold heightLap
  rw [hd, (HasDerivAt.fun_mul h1 hf').deriv]
  ring

/-- The height Laplacian of a quadratic `a + b h + q h²` is `2q - 2bh - 6qh²`. -/
theorem heightLap_quadratic (a b q h : ℝ) :
    heightLap (fun x => a + b * x + q * x ^ 2) h = 2 * q - 2 * b * h - 6 * q * h ^ 2 := by
  have hsq : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := fun x =>
    HasDerivAt.congr_deriv (hasDerivAt_pow 2 x) (by norm_num)
  have hf : ∀ x, HasDerivAt (fun x => a + b * x + q * x ^ 2) (b + 2 * q * x) x := fun x =>
    HasDerivAt.congr_deriv (HasDerivAt.fun_add
      (HasDerivAt.const_add a ((hasDerivAt_id' x).const_mul b)) ((hsq x).const_mul q)) (by ring)
  have hf' : HasDerivAt (fun x => b + 2 * q * x) (2 * q) h :=
    HasDerivAt.congr_deriv (HasDerivAt.const_add b ((hasDerivAt_id' h).const_mul (2 * q)))
      (by ring)
  rw [heightLap_eq hf hf']
  ring

/-- A function that agrees everywhere with the quadratic `a + b x + q x²` has height Laplacian
`2q - 2bh - 6qh²`. -/
private theorem heightLap_of_quadratic {f : ℝ → ℝ} {a b q : ℝ}
    (hf : ∀ x, f x = a + b * x + q * x ^ 2) (h : ℝ) :
    heightLap f h = 2 * q - 2 * b * h - 6 * q * h ^ 2 := by
  rw [show f = fun x => a + b * x + q * x ^ 2 from funext hf]
  exact heightLap_quadratic a b q h

/-- The height is an eigenfunction of the round Laplacian: `Δ_* h = -2h` (page, `#heat`). -/
theorem heightLap_height (h : ℝ) : heightLap (fun x => x) h = -2 * h := by
  rw [heightLap_of_quadratic (a := 0) (b := 1) (q := 0) (fun x => by ring)]
  ring

/-- The round Laplacian of the squared height: `Δ_*(h²) = 2 - 6h²` (page, `#heat` and
`#affine-proof`; equivalently `2h Δ_* h + 2|dh|²` with `|dh|² = 1 - h²`). -/
theorem heightLap_sq (h : ℝ) : heightLap (fun x => x ^ 2) h = 2 - 6 * h ^ 2 := by
  rw [heightLap_of_quadratic (a := 0) (b := 0) (q := 1) (fun x => by ring)]
  ring

/-- The Legendre polynomial `P = (3h² - 1)/2` is an eigenfunction: `Δ_* P = -6P`
(page, `#affine-proof`). -/
theorem heightLap_legendreP (h : ℝ) : heightLap legendreP h = -6 * legendreP h := by
  rw [heightLap_of_quadratic (a := -1 / 2) (b := 0) (q := 3 / 2)
    (fun x => by unfold legendreP; ring)]
  unfold legendreP
  ring

/-- The initial value of the difference of the two second variations, in the eigenbasis:
`(1 - h²)/2 = (1 - P(h))/3` (page, `#affine-proof`). -/
theorem one_sub_sq_div_two (h : ℝ) : (1 - h ^ 2) / 2 = (1 - legendreP h) / 3 := by
  unfold legendreP
  ring

/-- The time Laplacian of the first variation: `Δ_t v = c⁻¹ Δ_*(c h) = -2h` for `t < 1/2`.
The hypothesis `t < 1/2` gives `c(t) ≠ 0`, used to cancel `c⁻¹ c`. -/
theorem timeLap_firstVar (h : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    timeLap t (firstVar t) h = -2 * h := by
  have hc := (roundScale_pos ht).ne'
  unfold timeLap
  rw [heightLap_of_quadratic (a := 0) (b := roundScale t) (q := 0)
    (fun x => by unfold firstVar; ring), inv_mul_eq_iff_eq_mul₀ hc]
  ring

/-- The first variation `v = c(t) h` solves the heat equation `∂_t v = Δ_t v` for `t < 1/2`;
both sides equal `-2h` (page, `#heat`). -/
theorem firstVar_heat (h : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt (fun s => firstVar s h) (timeLap t (firstVar t) h) t := by
  rw [timeLap_firstVar h ht]
  exact HasDerivAt.congr_deriv ((hasDerivAt_roundScale t).mul_const h) (by ring)

/-- The time Laplacian of the second variation: `Δ_t w = -½ Δ_*(h²) = -1 + 3h²` for `t < 1/2`
(the hypothesis gives `c(t) ≠ 0`). -/
theorem timeLap_secondVar (h : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    timeLap t (secondVar t) h = -1 + 3 * h ^ 2 := by
  have hc := (roundScale_pos ht).ne'
  unfold timeLap
  rw [heightLap_of_quadratic (a := roundScale t / 2) (b := 0) (q := -(roundScale t / 2))
    (fun x => by unfold secondVar; ring), inv_mul_eq_iff_eq_mul₀ hc]
  ring

/-- The second variation `w = c(t)(1 - h²)/2` of the dilation path solves the inhomogeneous heat
equation `∂_t w = Δ_t w - 2h²` for `t < 1/2`: here `∂_t w = -(1 - h²)` and
`Δ_t w = -1 + 3h²` (page, `#heat`). -/
theorem secondVar_heat (h : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt (fun s => secondVar s h) (timeLap t (secondVar t) h - 2 * h ^ 2) t := by
  rw [timeLap_secondVar h ht]
  exact HasDerivAt.congr_deriv
    (((hasDerivAt_roundScale t).mul_const (1 - h ^ 2)).div_const 2) (by ring)

/-- The second variation of the dilation path is positive away from the poles: for `t < 1/2`
(so `c(t) > 0`) and `|h| < 1` (so `1 - h² > 0`), `w = c(t)(1 - h²)/2 > 0` (page, `#two-families`:
"the explicit solution gives `w_ψ ≥ 0`"). -/
theorem secondVar_pos {t h : ℝ} (ht : t < 1 / 2) (hh : |h| < 1) : 0 < secondVar t h := by
  have h2 : 0 < 1 - h ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one h).mpr hh)
  exact div_pos (mul_pos (roundScale_pos ht) h2) two_pos

/-- The time Laplacian of the affine second variation:
`Δ_t w_aff = c⁻¹ (c³ - c)(-6P)/3 = (c² - 1)(1 - 3h²)` for `t < 1/2` (so `c ≠ 0`). -/
private theorem timeLap_affineVar (h : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    timeLap t (affineVar t) h = (roundScale t ^ 2 - 1) * (1 - 3 * h ^ 2) := by
  have hc := (roundScale_pos ht).ne'
  unfold timeLap
  rw [heightLap_of_quadratic
    (a := (roundScale t - 1) / 3 - (roundScale t ^ 3 - roundScale t) / 6) (b := 0)
    (q := (roundScale t ^ 3 - roundScale t) / 2)
    (fun x => by unfold affineVar legendreP; ring), inv_mul_eq_iff_eq_mul₀ hc]
  ring

/-- The time derivative of the affine second variation at a fixed height:
`∂_t w_aff = (-2 + (2 - 6c²) P)/3`, from `c' = -2`. -/
private theorem hasDerivAt_affineVar (h t : ℝ) :
    HasDerivAt (fun s => affineVar s h)
      ((-2 + (2 - 6 * roundScale t ^ 2) * legendreP h) / 3) t := by
  have hc := hasDerivAt_roundScale t
  have h3 : HasDerivAt (fun s => roundScale s ^ 3) (3 * roundScale t ^ 2 * (-2)) t :=
    HasDerivAt.congr_deriv (HasDerivAt.fun_pow hc 3) (by norm_num)
  exact HasDerivAt.congr_deriv (HasDerivAt.div_const (HasDerivAt.fun_add
    (HasDerivAt.sub_const 1 hc) (HasDerivAt.mul_const (HasDerivAt.fun_sub h3 hc) (legendreP h)))
    3) (by ring)

/-- The affine second variation solves the same inhomogeneous heat equation as the dilation
path, `∂_t w_aff = Δ_t w_aff - 2h²`, for `t < 1/2` (page, `#two-families`; the check is the
algebra `(-2 + (2 - 6c²)P)/3 = (c² - 1)(1 - 3h²) - 2h²`). -/
theorem affineVar_heat (h : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt (fun s => affineVar s h) (timeLap t (affineVar t) h - 2 * h ^ 2) t := by
  rw [timeLap_affineVar h ht]
  exact HasDerivAt.congr_deriv (hasDerivAt_affineVar h t) (by unfold legendreP; ring)

/-- The affine second variation starts at zero: `w_aff(0, h) = 0`, since `c(0) = 1`. -/
theorem affineVar_zero (h : ℝ) : affineVar 0 h = 0 := by
  unfold affineVar roundScale
  ring

/-- The initial rate of the affine second variation (page, `#proof-affine-algebra`): at `t = 0`,
where `c = 1` and `c' = -2`, `∂_t w_aff(0, h) = (-2 - 4P(h))/3`, and this equals the source
`-2h²`. -/
theorem hasDerivAt_affineVar_zero (h : ℝ) :
    HasDerivAt (fun s => affineVar s h) ((-2 - 4 * legendreP h) / 3) 0 ∧
      (-2 - 4 * legendreP h) / 3 = -2 * h ^ 2 := by
  refine ⟨?_, by unfold legendreP; ring⟩
  exact HasDerivAt.congr_deriv (hasDerivAt_affineVar h 0) (by unfold roundScale; ring)

/-- Factorization of the affine second variation (page, `#affine-answer`), valid for all real
`t` and `h`: `w_aff = -(1 - c)²(c + 2)/6 - c(1 - c²)/2 · h²` with `c = c(t)`. -/
theorem affineVar_eq_factor (t h : ℝ) :
    affineVar t h = -((1 - roundScale t) ^ 2 * (roundScale t + 2)) / 6
      - roundScale t * (1 - roundScale t ^ 2) / 2 * h ^ 2 := by
  unfold affineVar legendreP
  ring

/-- At the equator `h = 0` the affine second variation is the first term alone:
`w_aff(t, 0) = -(1 - c)²(c + 2)/6`, of order `t²` as `t → 0` (the order is not proved here). -/
theorem affineVar_equator (t : ℝ) :
    affineVar t 0 = -((1 - roundScale t) ^ 2 * (roundScale t + 2)) / 6 := by
  rw [affineVar_eq_factor]
  ring

/-- The affine second variation is strictly negative at every height for `0 < t < 1/2` (page, the
paragraph after the figure `#affine-answer`). Here `0 < c < 1`: `0 < t` gives `c < 1`, so
`(1 - c)² > 0`, and `t < 1/2` gives `c > 0`, so `c + 2 > 0` and `c(1 - c²) ≥ 0`. The first term of
the factorization is then strictly negative and the second is nonpositive. -/
theorem affineVar_neg {t : ℝ} (h : ℝ) (ht₀ : 0 < t) (ht : t < 1 / 2) : affineVar t h < 0 := by
  have hc0 := roundScale_pos ht
  have hc1 : roundScale t < 1 := by unfold roundScale; linarith
  have h1 : 0 < (1 - roundScale t) ^ 2 * (roundScale t + 2) :=
    mul_pos (pow_pos (by linarith) 2) (by linarith)
  have h2 : 0 ≤ roundScale t * (1 - roundScale t ^ 2) / 2 * h ^ 2 := by
    have : 0 ≤ 1 - roundScale t ^ 2 := by nlinarith
    exact mul_nonneg (div_nonneg (mul_nonneg hc0.le this) zero_le_two) (sq_nonneg h)
  rw [affineVar_eq_factor]
  linarith

/-- The difference of the two second variations (page, `#affine-proof`), for all real `t`, `h`:
`w_ψ - w_aff = (1 - c³ P(h))/3`. At `t = 0` it is `(1 - P)/3 = (1 - h²)/2`. -/
theorem secondVar_sub_affineVar (t h : ℝ) :
    secondVar t h - affineVar t h = (1 - roundScale t ^ 3 * legendreP h) / 3 := by
  unfold secondVar affineVar legendreP
  ring

/-- `c⁻¹ c³ = c²` for every real `c`, including `c = 0` (where both sides vanish). -/
private theorem inv_mul_pow_three (c : ℝ) : c⁻¹ * c ^ 3 = c ^ 2 := by
  rcases eq_or_ne c 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- The mode `c³ P` solves the homogeneous heat equation `∂_t = Δ_t` (page, `#affine-proof`):
both sides equal `-6c² P`. This holds for every real `t` (at `t = 1/2` both sides vanish). -/
theorem cubeMode_heat (h t : ℝ) :
    HasDerivAt (fun s => roundScale s ^ 3 * legendreP h)
      (timeLap t (fun x => roundScale t ^ 3 * legendreP x) h) t := by
  have key := inv_mul_pow_three (roundScale t)
  have h3 : HasDerivAt (fun s => roundScale s ^ 3) (3 * roundScale t ^ 2 * (-2)) t :=
    HasDerivAt.congr_deriv (HasDerivAt.fun_pow (hasDerivAt_roundScale t) 3) (by norm_num)
  unfold timeLap
  rw [heightLap_of_quadratic (a := -(roundScale t ^ 3) / 2) (b := 0)
    (q := 3 * roundScale t ^ 3 / 2) (fun x => by unfold legendreP; ring)]
  exact HasDerivAt.congr_deriv (HasDerivAt.mul_const h3 (legendreP h))
    (by unfold legendreP; linear_combination (-(3 - 9 * h ^ 2)) * key)

/-- The difference `w_ψ - w_aff` solves the homogeneous heat equation `∂_t = Δ_t` (page,
`#affine-proof`: "the source cancels"); both sides equal `2c² P`. This holds for every real `t`. -/
theorem secondVar_sub_affineVar_heat (h t : ℝ) :
    HasDerivAt (fun s => secondVar s h - affineVar s h)
      (timeLap t (fun x => secondVar t x - affineVar t x) h) t := by
  have key := inv_mul_pow_three (roundScale t)
  have h3 : HasDerivAt (fun s => roundScale s ^ 3) (3 * roundScale t ^ 2 * (-2)) t :=
    HasDerivAt.congr_deriv (HasDerivAt.fun_pow (hasDerivAt_roundScale t) 3) (by norm_num)
  rw [show (fun s => secondVar s h - affineVar s h)
      = fun s => (1 - roundScale s ^ 3 * legendreP h) / 3 from
    funext fun s => secondVar_sub_affineVar s h]
  unfold timeLap
  rw [heightLap_of_quadratic (a := (1 + roundScale t ^ 3 / 2) / 3) (b := 0)
    (q := -(roundScale t ^ 3) / 2)
    (fun x => by rw [secondVar_sub_affineVar]; unfold legendreP; ring)]
  exact HasDerivAt.congr_deriv (HasDerivAt.div_const
    (HasDerivAt.const_sub 1 (HasDerivAt.mul_const h3 (legendreP h))) 3)
    (by unfold legendreP; linear_combination (1 - 3 * h ^ 2) * key)

end RicciFlow.Complex.SphereDilationHeatCheck
