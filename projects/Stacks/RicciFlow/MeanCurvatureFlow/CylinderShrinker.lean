/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.SphereCylinder
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Shrinking spheres and the round self-shrinker

Source: Differential Geometry Stacks Project, Mean Curvature Flow, index (#radius,
#cylinder-law); cylinders (#verify); gaussian (self-shrinkers).

We use the conventions of `RicciFlow.MeanCurvatureFlow.MeanCurvatureVector`: for `F : D → E`,
`H = Σᵢⱼ (g⁻¹)ᵢⱼ A(bᵢ, bⱼ)` is the trace of the second fundamental form (no factor `1/m`), and
mean curvature flow is `∂ₜF = H`. Write `m = dim D`.

* **Scaling.** For every real `c`, `H[c F] = c⁻¹ H[F]`. Multiplying `F` by `c ≠ 0` multiplies
  `dF` and `D²F` by `c`, the induced metric `g` by `c²`, and leaves the tangent space alone; so
  `H` picks up `c / c² = c⁻¹`. For `c = 0` both sides vanish (Lean's `0⁻¹ = 0`).
* **Shrinking spheres.** Let `φ` parametrize a piece of the unit sphere in a space `E` of
  dimension `m + 1`, so that `H[φ] = -m φ`
  (`SphereCylinder.meanCurvatureVector_of_sphere_codim_one`).
  Put `r(t) = √(r₀² - 2 m t)` and `F(t) = r(t) φ`. Whenever `2 m t < r₀²`, `r(t) > 0` and
  `∂ₜF = r'(t) φ = -(m / r(t)) φ = r(t)⁻¹ H[φ] = H[F(t)]`. The Lean derivative statement uses only
  this hypothesis. For the forward extinction reading take `m ≥ 1` and `r₀ > 0`: then `F` is a
  mean curvature flow on `t < r₀² / (2m)` and the sphere shrinks to a point at `t = r₀² / (2m)`;
  for the circle (`m = 1`) that time is `r₀² / 2`. For `m = 0` there is no extinction: then
  `2 m t < r₀²` holds for every `t` when `r₀ ≠ 0`, and the radius is the constant
  `√(r₀²) = |r₀|`.
* **Self-shrinker.** If `‖F‖² = 2m` near `x` (codimension one, `dF_x` injective), then
  `H = -(m / 2m) F`, that is `2 H = -F`. For `m ≥ 1`, the sphere of radius `√(2m)` is the
  self-shrinker that becomes extinct at time `1` under the flow above with `r₀ = √(2m)`. For
  `m = 0` the hypothesis only says `F = 0` near `x`, and there is no extinction.
-/

namespace RicciFlow.MeanCurvatureFlow.CylinderShrinker

open Filter Topology Module RicciFlow.MeanCurvatureFlow.MeanCurvatureVector
  RicciFlow.MeanCurvatureFlow.SphereCylinder

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [FiniteDimensional ℝ D] in
/-- The inverse of a scaled square matrix: `(k • G)⁻¹ = k⁻¹ • G⁻¹` for real `k ≠ 0`, with no
invertibility assumption on `G` (both sides are Mathlib's junk value `0` when `G` is singular). -/
theorem inv_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℝ} (hk : k ≠ 0)
    (G : Matrix ι ι ℝ) : (k • G)⁻¹ = k⁻¹ • G⁻¹ := by
  by_cases hG : IsUnit G.det
  · simpa [Units.smul_def] using Matrix.inv_smul' G (Units.mk0 k hk) hG
  · have hkG : ¬IsUnit (k • G).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero]
      rw [isUnit_iff_ne_zero, not_not] at hG
      simp [hG]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hG, Matrix.nonsing_inv_apply_not_isUnit _ hkG,
      smul_zero]

/-- **Scaling of the mean curvature vector.** For every real `c`, the mean curvature vector of
the dilated map `y ↦ c F(y)` at `x` is `c⁻¹` times that of `F`: `H[c F] = c⁻¹ H[F]`.
For `c ≠ 0`: `d(cF) = c dF` and `D²(cF) = c D²F`, so the tangent space is unchanged, the Gram
matrix becomes `c² g` (inverse `c⁻² g⁻¹`), and `A` becomes `c A`. For `c = 0` both sides are `0`.
No smoothness of `F` is assumed. -/
theorem meanCurvatureVector_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (F : D → E) (x : D) (b : Basis ι ℝ D) :
    meanCurvatureVector (fun y => c • F y) x b = c⁻¹ • meanCurvatureVector F x b := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [meanCurvatureVector, secondFundamentalForm, normalPart]
  have h1 : fderiv ℝ (fun y => c • F y) = c • fderiv ℝ F :=
    fderiv_const_smul_field (𝕜 := ℝ) (f := F) c
  have h2 : fderiv ℝ (fderiv ℝ (fun y => c • F y)) = c • fderiv ℝ (fderiv ℝ F) := by
    rw [h1]
    exact fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ F) c
  have hT : tangentSpace (fun y => c • F y) x = tangentSpace F x := by
    simp only [tangentSpace, h1, Pi.smul_apply, ContinuousLinearMap.toLinearMap_smul]
    exact LinearMap.range_smul _ c hc
  have hA : ∀ u v, secondFundamentalForm (fun y => c • F y) x u v =
      c • secondFundamentalForm F x u v := by
    intro u v
    simp only [secondFundamentalForm, normalPart, h2, Pi.smul_apply,
      smul_apply, starProjection_congr hT, map_smul, smul_sub]
  have hg : gram (fun y => c • F y) x b = (c ^ 2) • gram F x b := by
    ext i j
    simp only [gram, h1, Pi.smul_apply, smul_apply, real_inner_smul_left,
      real_inner_smul_right, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [meanCurvatureVector, meanCurvatureVector, hg, inv_smul_matrix (pow_ne_zero 2 hc),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hA, Matrix.smul_apply, smul_smul, smul_smul, smul_eq_mul]
  congr 1
  field_simp

/-- **Shrinking spheres solve mean curvature flow.** Let `φ : D → E` be `C²` at `x`, lie on the
unit sphere near `x` (`‖φ‖² = 1`), have injective differential at `x`, and let `E` have
dimension `m + 1` where `m = dim D`. Put `r(s) = √(r₀² - 2 m s)`. At any time `t` with
`2 m t < r₀²` (so `r(t) > 0`), the curve `s ↦ r(s) φ(x)` has velocity equal to the mean
curvature vector of `r(t) φ` at `x`: `∂ₜ(r φ) = H[r(t) φ]`. Velocity: `r' = -m / r`.
Curvature: `H[r φ] = r⁻¹ H[φ] = -(m / r) φ` by scaling and the codimension-one sphere formula
(which uses `C²`, the sphere condition, injectivity and the dimension count). -/
theorem hasDerivAt_shrinkingSphere {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : D → E} {x : D} (hφ : ContDiffAt ℝ 2 φ x) (hS : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1)
    (hinj : Function.Injective (fderiv ℝ φ x)) (hdim : finrank ℝ E = finrank ℝ D + 1)
    (b : Basis ι ℝ D) {r₀ t : ℝ} (ht : 2 * (finrank ℝ D : ℝ) * t < r₀ ^ 2) :
    HasDerivAt (fun s : ℝ => Real.sqrt (r₀ ^ 2 - 2 * (finrank ℝ D : ℝ) * s) • φ x)
      (meanCurvatureVector (fun y => Real.sqrt (r₀ ^ 2 - 2 * (finrank ℝ D : ℝ) * t) • φ y)
        x b) t := by
  set m : ℝ := (finrank ℝ D : ℝ)
  have hpos : 0 < r₀ ^ 2 - 2 * m * t := by linarith
  have hsq : 0 < Real.sqrt (r₀ ^ 2 - 2 * m * t) := Real.sqrt_pos.mpr hpos
  have hS1 : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using hS
  have hH := meanCurvatureVector_of_sphere_codim_one hφ hS1 hinj hdim b
  have hlin : HasDerivAt (fun s : ℝ => r₀ ^ 2 - 2 * m * s) (-(2 * m)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * m)).const_sub (r₀ ^ 2)
  have hd := (hlin.sqrt hpos.ne').smul_const (φ x)
  convert hd using 1
  rw [meanCurvatureVector_smul, hH, smul_smul]
  congr 1
  field_simp
  ring

/-- **The round self-shrinker.** If `‖F‖² = 2m` near `x` (`m = dim D`), `F` is `C²` at `x`,
`dF_x` is injective and `dim E = m + 1`, then `2 H = -F x`. This is the sphere formula
`H = -(m / r²) F` with `r² = 2m`. When `m = 0` the hypothesis forces `F x = 0` and both sides
vanish. -/
theorem two_smul_meanCurvatureVector_of_selfShrinker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : D → E} {x : D} (hF : ContDiffAt ℝ 2 F x)
    (hS : ∀ᶠ y in 𝓝 x, ‖F y‖ ^ 2 = 2 * (finrank ℝ D : ℝ))
    (hinj : Function.Injective (fderiv ℝ F x)) (hdim : finrank ℝ E = finrank ℝ D + 1)
    (b : Basis ι ℝ D) :
    (2 : ℝ) • meanCurvatureVector F x b = -F x := by
  set m : ℝ := (finrank ℝ D : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hS' : ∀ᶠ y in 𝓝 x, ‖F y‖ ^ 2 = Real.sqrt (2 * m) ^ 2 := by
    exact hS.mono fun y hy => by rw [hy, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * m)]
  rw [meanCurvatureVector_of_sphere_codim_one hF hS' hinj hdim b,
    Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * m), smul_smul]
  rcases eq_or_lt_of_le hm with h0 | hpos
  · have hFx : ‖F x‖ ^ 2 = 2 * m := hS.self_of_nhds
    rw [← h0, mul_zero] at hFx
    have : F x = 0 := by simpa using hFx
    simp [this]
  · have : (2 : ℝ) * -(m / (2 * m)) = -1 := by
      field_simp
    rw [this, neg_one_smul]

end RicciFlow.MeanCurvatureFlow.CylinderShrinker
