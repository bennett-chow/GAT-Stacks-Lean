/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # The convexity certificate for the spiraling tube scale

Source: Differential Geometry Stacks Project, geometric analysis, harmonic maps,
`twisting.html` (sections `#tangent`, `#matrix`, `#mixed-entry`, `#frame`, `#normal`).

In polar coordinates `(r, φ)` on a punctured disk, the page uses the phase
`ψ = φ - ω log r` with twist rate `ω = 1/3`, the warping function
`h(ψ) = 1 + (3/10) sin ψ` and the scale `q = r h(ψ)`. A curve of **fixed phase** `ψ` is a
logarithmic spiral, along which `q` varies proportionally to `r`. A small positive **level** of
`q` is a closed curve: at fixed angle `q_r = b > 2/3`, so `q = λ` has a unique radius, between
`10λ/13` and `10λ/7` by the bounds on `h`, and periodicity closes the curve (the nested levels
of the page).
The tube scale is `A = 1 + c + e^{-1/q}`. Write `h'`, `h''` for the derivatives of `h`, and
`b = h - ω h'`, `d = h'`, `k = h' - ω h''` (all functions of `ψ`).

* (a) Polar derivatives: `∂_r q = b`, `∂_φ q = r d`, `∂_r b = -ω k / r`,
  `∂_r d = -ω h'' / r`, `∂_φ b = k`. In the orthonormal polar frame
  `e_r = ∂_r`, `e_φ = r⁻¹ ∂_φ` the Hessian of `q`, multiplied by `r`, has entries
  `r Hess q(e_r, e_r) = -ω k`, `r Hess q(e_r, e_φ) = -ω h''` in both orders, and
  `r Hess q(e_φ, e_φ) = b + h''`. The mixed entry is symmetric only after the frame
  correction `-q_φ / r`: the naive entry `∂_φ ∂_r q = k` generally differs from `-ω h''`; the
  difference is `d = h'`, which vanishes at `ψ = π/2`. The frame correction works at every
  angle.
* (b) Uniform bounds valid for every `ψ`, from the amplitude bound
  `|α sin ψ + β cos ψ| ≤ √(α² + β²)`.
* (c) The direction `T = -(d/b) e_r + e_φ` is tangent to the level set (`dq(T) = 0`), and
  `r Hess q(T, T) > 3/4`.
* (d) For `F(q) = e^{-1/q}`: `F' = e^{-1/q} / q²` and `F'' / F' = 1/q² - 2/q`.
* (e) Positivity: for `0 < r ≤ 1/10`, the quadratic form with entries
  `a₁₁ = -ω k + b² (1/(r h²) - 2/h)`, `a₁₂ = e_r ⬝ M T`, `a₂₂ = T ⬝ M T` (where `M` is the
  matrix of `r Hess q` in the polar frame) is positive definite.

How (e) is used on the page (the assembly is not proved here as a Lean statement):
`Hess A = F'(q) (Hess q + (F''/F')(q) dq ⊗ dq)`, and in the basis `(e_r, T)` the
matrix of `r Hess A / F'(q)` is `[[a₁₁, a₁₂], [a₁₂, a₂₂]]`, because `dq(e_r) = b`, `dq(T) = 0`
and `r (1/q² - 2/q) b² = b² (1/(r h²) - 2/h)`. Hence `A` is strictly convex on the punctured
disk of radius `1/10`. The page says "sufficiently small"; the radius `1/10` is our explicit,
crude choice and is not sharp.
-/

namespace RicciFlow.Analysis.TwistingWarpHessian

open Matrix

/-- The twist rate `ω = 1/3` of the spiral phase `ψ = φ - ω log r`. -/
noncomputable def twist : ℝ := 1 / 3

/-- The warping function `h(ψ) = 1 + (3/10) sin ψ`; it takes values in `[7/10, 13/10]`. -/
noncomputable def warp (ψ : ℝ) : ℝ := 1 + 3 / 10 * Real.sin ψ

/-- The first derivative `h'(ψ) = (3/10) cos ψ` (the page's `d`). -/
noncomputable def warpD (ψ : ℝ) : ℝ := 3 / 10 * Real.cos ψ

/-- The second derivative `h''(ψ) = -(3/10) sin ψ`. -/
noncomputable def warpDD (ψ : ℝ) : ℝ := -(3 / 10 * Real.sin ψ)

/-- The radial coefficient `b = h - ω h'`; it is the radial derivative `∂_r q`. -/
noncomputable def radialCoef (ψ : ℝ) : ℝ := warp ψ - twist * warpD ψ

/-- The mixed coefficient `k = h' - ω h''`; it is the derivative `db/dψ`. -/
noncomputable def mixedCoef (ψ : ℝ) : ℝ := warpD ψ - twist * warpDD ψ

/-- The spiral phase `ψ = φ - ω log r` (used for `r > 0`). -/
noncomputable def phase (r φ : ℝ) : ℝ := φ - twist * Real.log r

/-- The scale `q(r, φ) = r h(φ - ω log r)` in polar coordinates. -/
noncomputable def scale (r φ : ℝ) : ℝ := r * warp (phase r φ)

/-- The matrix `M` of `r Hess q` in the orthonormal polar frame `(e_r, e_φ)`:
`[[-ω k, -ω h''], [-ω h'', b + h'']]` (see `polar_hessian`). -/
noncomputable def frameHess (ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-twist * mixedCoef ψ, -twist * warpDD ψ; -twist * warpDD ψ, radialCoef ψ + warpDD ψ]

/-- The level-set tangent `T = -(d/b) e_r + e_φ`, in frame coordinates. -/
noncomputable def tangentDir (ψ : ℝ) : Fin 2 → ℝ := ![-(warpD ψ / radialCoef ψ), 1]

/-- The entry `a₁₁ = -ω k + b² (1/(r h²) - 2/h)`: the radial entry of `r Hess q` plus the
reweighting term `r (1/q² - 2/q) (dq(e_r))²` with `q = r h`. -/
noncomputable def formRR (r ψ : ℝ) : ℝ :=
  -twist * mixedCoef ψ + radialCoef ψ ^ 2 * (1 / (r * warp ψ ^ 2) - 2 / warp ψ)

/-- The entry `a₁₂ = ω k (d/b) - ω h''`; it equals `e_r ⬝ M T` (see `twisting_form_pos`).
The reweighting adds nothing here because `dq(T) = 0`. -/
noncomputable def formRT (ψ : ℝ) : ℝ :=
  twist * mixedCoef ψ * (warpD ψ / radialCoef ψ) - twist * warpDD ψ

lemma hasDerivAt_warp (ψ : ℝ) : HasDerivAt warp (warpD ψ) ψ :=
  ((Real.hasDerivAt_sin ψ).const_mul (3 / 10)).const_add 1

lemma hasDerivAt_warpD (ψ : ℝ) : HasDerivAt warpD (warpDD ψ) ψ := by
  unfold warpD warpDD
  exact ((Real.hasDerivAt_cos ψ).const_mul (3 / 10)).congr_deriv (by ring)

lemma hasDerivAt_warpDD (ψ : ℝ) : HasDerivAt warpDD (-warpD ψ) ψ := by
  unfold warpD warpDD
  exact ((Real.hasDerivAt_sin ψ).const_mul (3 / 10)).neg

lemma hasDerivAt_radialCoef (ψ : ℝ) : HasDerivAt radialCoef (mixedCoef ψ) ψ :=
  (hasDerivAt_warp ψ).sub ((hasDerivAt_warpD ψ).const_mul twist)

/-- Radial derivative of the phase: `∂_r ψ = -ω / r` (uses `r ≠ 0` for `log`). -/
lemma hasDerivAt_phase_radial {r : ℝ} (hr : r ≠ 0) (φ : ℝ) :
    HasDerivAt (fun s => phase s φ) (-twist / r) r := by
  unfold phase
  exact (((Real.hasDerivAt_log hr).const_mul twist).const_sub φ).congr_deriv (by ring)

/-- Angular derivative of the phase: `∂_φ ψ = 1`. -/
lemma hasDerivAt_phase_angle (r φ : ℝ) : HasDerivAt (fun θ => phase r θ) 1 φ :=
  (hasDerivAt_id φ).sub_const _

/-- Chain rule along the radial variable. -/
lemma comp_phase_radial {f f' : ℝ → ℝ} (hf : ∀ ψ, HasDerivAt f (f' ψ) ψ) {r : ℝ}
    (hr : r ≠ 0) (φ : ℝ) :
    HasDerivAt (fun s => f (phase s φ)) (-twist * f' (phase r φ) / r) r := by
  exact ((hf (phase r φ)).comp r (hasDerivAt_phase_radial hr φ)).congr_deriv (by ring)

/-- Chain rule along the angular variable. -/
lemma comp_phase_angle {f f' : ℝ → ℝ} (hf : ∀ ψ, HasDerivAt f (f' ψ) ψ) (r φ : ℝ) :
    HasDerivAt (fun θ => f (phase r θ)) (f' (phase r φ)) φ := by
  exact ((hf (phase r φ)).comp φ (hasDerivAt_phase_angle r φ)).congr_deriv (mul_one _)

/-- `∂_φ q = r h'(ψ)`, valid for every `r` (no positivity needed). -/
lemma hasDerivAt_scale_angle (r φ : ℝ) :
    HasDerivAt (fun θ => scale r θ) (r * warpD (phase r φ)) φ :=
  (comp_phase_angle hasDerivAt_warp r φ).const_mul r

/-- `∂_r q = b(ψ)` for `r > 0`. -/
lemma hasDerivAt_scale_radial {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    HasDerivAt (fun s => scale s φ) (radialCoef (phase r φ)) r := by
  refine (hasDerivAt_id' (x := r)).mul (comp_phase_radial hasDerivAt_warp hr.ne' φ)
    |>.congr_deriv ?_
  unfold radialCoef
  field_simp
  ring

/-- **Polar derivatives of the twisting scale** (page `#tangent`, `#matrix`). For `r > 0`, with
`ψ = φ - ω log r`: `∂_r q = b`, `∂_φ q = r d`, `∂_r b(ψ) = -ω k / r`,
`∂_r d(ψ) = -ω h'' / r` and `∂_φ b(ψ) = k`. The hypothesis `0 < r` is used for the
derivative of `log r`. -/
theorem polar_derivatives {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    HasDerivAt (fun s => scale s φ) (radialCoef (phase r φ)) r ∧
    HasDerivAt (fun θ => scale r θ) (r * warpD (phase r φ)) φ ∧
    HasDerivAt (fun s => radialCoef (phase s φ)) (-twist * mixedCoef (phase r φ) / r) r ∧
    HasDerivAt (fun s => warpD (phase s φ)) (-twist * warpDD (phase r φ) / r) r ∧
    HasDerivAt (fun θ => radialCoef (phase r θ)) (mixedCoef (phase r φ)) φ :=
  ⟨hasDerivAt_scale_radial hr φ, hasDerivAt_scale_angle r φ,
    comp_phase_radial hasDerivAt_radialCoef hr.ne' φ,
    comp_phase_radial hasDerivAt_warpD hr.ne' φ, comp_phase_angle hasDerivAt_radialCoef r φ⟩

/-- **The polar-frame Hessian of the scale** (page `#matrix`, `#mixed-entry`, `#frame`).
For `r > 0`, with `ψ = φ - ω log r`, multiplied by `r`:
* `r ∂_r² q = -ω k`;
* `r ∂_r (q_φ / r) = -ω h''` (the `(e_r, e_φ)` entry);
* the naive mixed derivative `∂_φ ∂_r q` equals `k`, which generally differs from `-ω h''`
  (the difference `h'` vanishes at `ψ = π/2`);
* `r (∂_φ q_r - q_φ / r) / r = -ω h''` (the `(e_φ, e_r)` entry, including the frame
  correction `-q_φ / r`), so the frame matrix is symmetric because `k - d = -ω h''`;
* `r (q_φφ / r² + q_r / r) = b + h''` (the `(e_φ, e_φ)` entry; `q_r / r` is the frame term).
The hypothesis `0 < r` keeps `r` and nearby radii in the domain of `log`. -/
theorem polar_hessian {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    r * deriv (fun s => deriv (fun t => scale t φ) s) r = -twist * mixedCoef (phase r φ) ∧
    r * deriv (fun s => deriv (fun θ => scale s θ) φ / s) r = -twist * warpDD (phase r φ) ∧
    deriv (fun θ => deriv (fun t => scale t θ) r) φ = mixedCoef (phase r φ) ∧
    r * ((deriv (fun θ => deriv (fun t => scale t θ) r) φ - deriv (fun θ => scale r θ) φ / r)
      / r) = -twist * warpDD (phase r φ) ∧
    r * (deriv (fun θ => deriv (fun θ' => scale r θ') θ) φ / r ^ 2
      + deriv (fun t => scale t φ) r / r) = radialCoef (phase r φ) + warpDD (phase r φ) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hrr : deriv (fun s => deriv (fun t => scale t φ) s) r
      = -twist * mixedCoef (phase r φ) / r := by
    have hev : (fun s => deriv (fun t => scale t φ) s) =ᶠ[nhds r]
        fun s => radialCoef (phase s φ) := by
      filter_upwards [lt_mem_nhds hr] with s hs
      exact (hasDerivAt_scale_radial hs φ).deriv
    rw [hev.deriv_eq]
    exact (comp_phase_radial hasDerivAt_radialCoef hr0 φ).deriv
  have hrphi : deriv (fun s => deriv (fun θ => scale s θ) φ / s) r
      = -twist * warpDD (phase r φ) / r := by
    have hev : (fun s => deriv (fun θ => scale s θ) φ / s) =ᶠ[nhds r]
        fun s => warpD (phase s φ) := by
      filter_upwards [lt_mem_nhds hr] with s hs
      rw [(hasDerivAt_scale_angle s φ).deriv]
      field_simp
    rw [hev.deriv_eq]
    exact (comp_phase_radial hasDerivAt_warpD hr0 φ).deriv
  have hphir : deriv (fun θ => deriv (fun t => scale t θ) r) φ = mixedCoef (phase r φ) := by
    have hfun : (fun θ => deriv (fun t => scale t θ) r) = fun θ => radialCoef (phase r θ) := by
      funext θ
      exact (hasDerivAt_scale_radial hr θ).deriv
    rw [hfun]
    exact (comp_phase_angle hasDerivAt_radialCoef r φ).deriv
  have hphiphi : deriv (fun θ => deriv (fun θ' => scale r θ') θ) φ
      = r * warpDD (phase r φ) := by
    have hfun : (fun θ => deriv (fun θ' => scale r θ') θ) = fun θ => r * warpD (phase r θ) := by
      funext θ
      exact (hasDerivAt_scale_angle r θ).deriv
    rw [hfun]
    exact ((comp_phase_angle hasDerivAt_warpD r φ).const_mul r).deriv
  refine ⟨?_, ?_, hphir, ?_, ?_⟩
  · rw [hrr]
    field_simp
  · rw [hrphi]
    field_simp
  · rw [hphir, (hasDerivAt_scale_angle r φ).deriv]
    simp only [mixedCoef]
    field_simp
    ring
  · rw [hphiphi, (hasDerivAt_scale_radial hr φ).deriv]
    field_simp
    ring

/-- `1 / √10 = √(1/10)`, the amplitude of `(3 sin ψ ∓ cos ψ)/10`. -/
lemma one_div_sqrt_ten : 1 / Real.sqrt 10 = Real.sqrt (1 / 10) := by
  rw [one_div, one_div, Real.sqrt_inv]

/-- **Uniform bounds on the coefficients** (page `#tangent`), valid for every `ψ`:
`|b - 1| ≤ 1/√10`, `|k| ≤ 1/√10 < 1/3`, `|d| ≤ 3/10`, `|h''| ≤ 3/10`,
`b + h'' = 1 - ω d ≥ 9/10`, `b > 2/3` and `|d / b| < 1/2`. The first two use the amplitude
bound `(α sin ψ + β cos ψ)² ≤ α² + β²` (Cauchy–Schwarz with `sin² + cos² = 1`). -/
theorem uniform_bounds (ψ : ℝ) :
    |radialCoef ψ - 1| ≤ 1 / Real.sqrt 10 ∧ |mixedCoef ψ| ≤ 1 / Real.sqrt 10 ∧
    1 / Real.sqrt 10 < 1 / 3 ∧ |warpD ψ| ≤ 3 / 10 ∧ |warpDD ψ| ≤ 3 / 10 ∧
    radialCoef ψ + warpDD ψ = 1 - twist * warpD ψ ∧ 9 / 10 ≤ radialCoef ψ + warpDD ψ ∧
    2 / 3 < radialCoef ψ ∧ |warpD ψ / radialCoef ψ| < 1 / 2 := by
  have hsc := Real.sin_sq_add_cos_sq ψ
  have hs1 := Real.sin_le_one ψ
  have hs2 := Real.neg_one_le_sin ψ
  have hc1 := Real.cos_le_one ψ
  have hc2 := Real.neg_one_le_cos ψ
  have hb : |radialCoef ψ - 1| ≤ 1 / Real.sqrt 10 := by
    rw [one_div_sqrt_ten]
    apply Real.abs_le_sqrt
    simp only [radialCoef, warp, warpD, twist]
    nlinarith [sq_nonneg (Real.sin ψ + 3 * Real.cos ψ)]
  have hk : |mixedCoef ψ| ≤ 1 / Real.sqrt 10 := by
    rw [one_div_sqrt_ten]
    apply Real.abs_le_sqrt
    simp only [mixedCoef, warpD, warpDD, twist]
    nlinarith [sq_nonneg (Real.cos ψ - 3 * Real.sin ψ)]
  have h3 : 1 / Real.sqrt 10 < 1 / 3 := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hd : |warpD ψ| ≤ 3 / 10 := by
    rw [abs_le]
    simp only [warpD]
    constructor <;> linarith
  have hdd : |warpDD ψ| ≤ 3 / 10 := by
    rw [abs_le]
    simp only [warpDD]
    constructor <;> linarith
  have hsum : radialCoef ψ + warpDD ψ = 1 - twist * warpD ψ := by
    simp only [radialCoef, warp, warpD, warpDD]
    ring
  have hb23 : 2 / 3 < radialCoef ψ := by
    have := (abs_le.mp hb).1
    linarith
  refine ⟨hb, hk, h3, hd, hdd, hsum, ?_, hb23, ?_⟩
  · rw [hsum]
    simp only [twist, warpD]
    linarith
  · have hbpos : 0 < radialCoef ψ := by linarith
    rw [abs_div, abs_of_pos hbpos, div_lt_iff₀ hbpos]
    linarith

/-- **The level-set tangent and its Hessian value** (page `#tangent`). The frame vector
`T = -(d/b) e_r + e_φ` satisfies `dq(T) = b T₀ + d T₁ = 0`, and with `u = d/b`,
`T ⬝ M T = b + h'' + 2 ω h'' u - ω k u² > 3/4`, because `b + h'' ≥ 9/10`,
`|2 ω h'' u| ≤ 1/10` and `|ω k u²| ≤ 1/36` (`uniform_bounds`; `b > 2/3` makes `b ≠ 0`). -/
theorem tangent_value (ψ : ℝ) :
    radialCoef ψ * tangentDir ψ 0 + warpD ψ * tangentDir ψ 1 = 0 ∧
    tangentDir ψ ⬝ᵥ frameHess ψ *ᵥ tangentDir ψ = radialCoef ψ + warpDD ψ
      + 2 * twist * warpDD ψ * (warpD ψ / radialCoef ψ)
      - twist * mixedCoef ψ * (warpD ψ / radialCoef ψ) ^ 2 ∧
    3 / 4 < tangentDir ψ ⬝ᵥ frameHess ψ *ᵥ tangentDir ψ := by
  obtain ⟨-, hk, h3, -, hdd, -, h910, hb23, hu⟩ := uniform_bounds ψ
  have hb0 : radialCoef ψ ≠ 0 := by linarith
  have hval : tangentDir ψ ⬝ᵥ frameHess ψ *ᵥ tangentDir ψ = radialCoef ψ + warpDD ψ
      + 2 * twist * warpDD ψ * (warpD ψ / radialCoef ψ)
      - twist * mixedCoef ψ * (warpD ψ / radialCoef ψ) ^ 2 := by
    simp only [tangentDir, frameHess, dotProduct, mulVec, Fin.sum_univ_two, cons_val_zero,
      cons_val_one, of_apply, cons_val', empty_val', cons_val_fin_one]
    ring
  refine ⟨?_, hval, ?_⟩
  · simp only [tangentDir, cons_val_zero, cons_val_one]
    field_simp
    ring
  · rw [hval]
    set u := warpD ψ / radialCoef ψ
    have h1 : |warpDD ψ * u| ≤ 3 / 10 * (1 / 2) := by
      rw [abs_mul]
      exact mul_le_mul hdd hu.le (abs_nonneg _) (by norm_num)
    have h2 : |mixedCoef ψ * u ^ 2| ≤ 1 / 3 * (1 / 2) ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hk.trans h3.le) (pow_le_pow_left₀ (abs_nonneg _) hu.le 2)
        (by positivity) (by norm_num)
    have h1' := (abs_le.mp h1).1
    have h2' := (abs_le.mp h2).2
    simp only [twist]
    nlinarith

/-- **The reweighting function** (page `#normal`). For `q > 0` and `F(q) = e^{-1/q}`:
`F'(q) = e^{-1/q} / q²`, and the derivative of `F'` is `F'(q) (1/q² - 2/q)`, i.e.
`F''/F' = 1/q² - 2/q`, which is large and positive for small `q`. The hypothesis `0 < q`
supplies `q ≠ 0`. -/
theorem reweight_derivs {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun x => Real.exp (-1 / x)) (Real.exp (-1 / q) / q ^ 2) q ∧
    HasDerivAt (fun x => Real.exp (-1 / x) / x ^ 2)
      (Real.exp (-1 / q) / q ^ 2 * (1 / q ^ 2 - 2 / q)) q := by
  have hq0 : q ≠ 0 := hq.ne'
  have hinv : HasDerivAt (fun x : ℝ => -1 / x) (1 / q ^ 2) q := by
    refine ((hasDerivAt_const q (-1 : ℝ)).div (hasDerivAt_id' q) hq0).congr_deriv ?_
    ring
  have h1 : HasDerivAt (fun x => Real.exp (-1 / x)) (Real.exp (-1 / q) / q ^ 2) q := by
    convert hinv.exp using 1
    ring
  refine ⟨h1, ?_⟩
  have := h1.div (hasDerivAt_pow 2 q) (pow_ne_zero 2 hq0)
  convert this using 1
  field_simp
  ring

/-- **Positive definiteness of a 2 × 2 symmetric form.** If `c > 0` and `a c - b² > 0` then
`a x² + 2 b x y + c y² > 0` whenever `(x, y) ≠ (0, 0)`. Proof by completing the square:
`c (a x² + 2 b x y + c y²) = (c y + b x)² + (a c - b²) x²`. -/
theorem quadratic_pos {a b c : ℝ} (hc : 0 < c) (hdet : 0 < a * c - b ^ 2) {x y : ℝ}
    (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := hxy.resolve_left (fun h => h rfl)
    have : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy))
    have hz : a * 0 ^ 2 + 2 * b * 0 * y + c * y ^ 2 = c * y ^ 2 := by ring
    rw [hz]
    exact mul_pos hc this
  · have hx2 : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx))
    have key : c * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2)
        = (c * y + b * x) ^ 2 + (a * c - b ^ 2) * x ^ 2 := by ring
    have hpos : 0 < c * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by
      rw [key]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet hx2)
    exact pos_of_mul_pos_right hpos hc.le

/-- **Positivity of the reweighted Hessian form** (page `#normal`). For `0 < r ≤ 1/10` and
every `ψ`, in the basis `(e_r, T)`, the form with entries `a₁₁ = formRR r ψ`,
`a₁₂ = formRT ψ = e_r ⬝ M T` and `a₂₂ = T ⬝ M T` has `a₂₂ > 0` and `a₁₁ a₂₂ - a₁₂² > 0`,
hence is positive definite. Estimates: `a₂₂ > 3/4` (`tangent_value`); `h ∈ [7/10, 13/10]` and
`r ≤ 1/10` give `1/(r h²) - 2/h ≥ 1000/169 - 20/7 ≥ 3`, so with `b² ≥ 4/9` and `|ω k| ≤ 1/9`
we get `a₁₁ ≥ 11/9` (the Lean proof uses only `a₁₁ ≥ 1`); and
`|a₁₂| ≤ 1/18 + 1/10 ≤ 1/6`. The bound `r ≤ 1/10` is used only for
`a₁₁`; it is a crude explicit choice (at `r = 1`, `ψ = π/2` one has `a₁₁ < 0`). -/
theorem twisting_form_pos {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 10) (ψ : ℝ) :
    formRT ψ = ![1, 0] ⬝ᵥ frameHess ψ *ᵥ tangentDir ψ ∧
    0 < tangentDir ψ ⬝ᵥ frameHess ψ *ᵥ tangentDir ψ ∧
    0 < formRR r ψ * (tangentDir ψ ⬝ᵥ frameHess ψ *ᵥ tangentDir ψ) - formRT ψ ^ 2 ∧
    ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < formRR r ψ * x ^ 2 + 2 * formRT ψ * x * y
      + (tangentDir ψ ⬝ᵥ frameHess ψ *ᵥ tangentDir ψ) * y ^ 2 := by
  obtain ⟨-, hk, h3, -, hdd, -, -, hb23, hu⟩ := uniform_bounds ψ
  obtain ⟨-, -, hT⟩ := tangent_value ψ
  set a₂₂ := tangentDir ψ ⬝ᵥ frameHess ψ *ᵥ tangentDir ψ
  have hRT : formRT ψ = ![1, 0] ⬝ᵥ frameHess ψ *ᵥ tangentDir ψ := by
    simp only [formRT, tangentDir, frameHess, dotProduct, mulVec, Fin.sum_univ_two,
      cons_val_zero, cons_val_one, of_apply, cons_val', empty_val', cons_val_fin_one]
    ring
  -- bounds on the warp `h ∈ [7/10, 13/10]`
  have hs1 := Real.sin_le_one ψ
  have hs2 := Real.neg_one_le_sin ψ
  have hh1 : 7 / 10 ≤ warp ψ := by simp only [warp]; linarith
  have hh2 : warp ψ ≤ 13 / 10 := by simp only [warp]; linarith
  have hhpos : 0 < warp ψ := by linarith
  -- the reweighting factor is at least 3
  have hX : 3 ≤ 1 / (r * warp ψ ^ 2) - 2 / warp ψ := by
    have hrh2 : r * warp ψ ^ 2 ≤ 1 / 10 * (13 / 10) ^ 2 := by
      have : warp ψ ^ 2 ≤ (13 / 10) ^ 2 := pow_le_pow_left₀ hhpos.le hh2 2
      exact mul_le_mul hr1 this (by positivity) (by norm_num)
    have hA : 1 / (1 / 10 * (13 / 10) ^ 2) ≤ 1 / (r * warp ψ ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hrh2
    have hB : 2 / warp ψ ≤ 20 / 7 := by
      rw [div_le_iff₀ hhpos]
      linarith
    have hc : (1 : ℝ) / (1 / 10 * (13 / 10) ^ 2) = 1000 / 169 := by norm_num
    linarith
  have hb2 : 4 / 9 ≤ radialCoef ψ ^ 2 := by nlinarith
  have hkk := (abs_le.mp (hk.trans h3.le)).2
  have hRR : 1 ≤ formRR r ψ := by
    simp only [formRR, twist]
    nlinarith
  -- the off-diagonal entry is small
  have hRTb : |formRT ψ| ≤ 1 / 6 := by
    have h1 : |mixedCoef ψ * (warpD ψ / radialCoef ψ)| ≤ 1 / 3 * (1 / 2) := by
      rw [abs_mul]
      exact mul_le_mul (hk.trans h3.le) hu.le (abs_nonneg _) (by norm_num)
    have := (abs_le.mp h1)
    have := (abs_le.mp hdd)
    rw [abs_le]
    simp only [formRT, twist]
    constructor <;> nlinarith
  have hRT2 : formRT ψ ^ 2 ≤ 1 / 36 := by
    have := (abs_le.mp hRTb)
    nlinarith
  have hdet : 0 < formRR r ψ * a₂₂ - formRT ψ ^ 2 := by nlinarith
  have ha₂₂ : 0 < a₂₂ := by linarith
  refine ⟨hRT, ha₂₂, hdet, fun x y hxy => quadratic_pos ha₂₂ hdet hxy⟩

end RicciFlow.Analysis.TwistingWarpHessian
