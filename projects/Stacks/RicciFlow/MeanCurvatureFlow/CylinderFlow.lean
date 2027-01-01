/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.CylinderProduct
import RicciFlow.MeanCurvatureFlow.CylinderShrinker
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The shrinking round cylinder solves mean curvature flow

Source: Differential Geometry Stacks Project, Mean Curvature Flow, singularities, generic
interval, round (#curvature); singularities, cylinders.

We use the conventions of `RicciFlow.MeanCurvatureFlow.MeanCurvatureVector`: `H` is the trace of
the second fundamental form (no factor `1/m`) and mean curvature flow is `∂ₛF = H`.

Let `φ : D₁ → E₁` parametrize a piece of the unit sphere (`‖φ‖² = 1` near `x`, `φ` of class
`C²`, `dφ_x` injective) in a space of dimension `k + 1`, where `k = dim D₁`. Let `L : D₂ → E₂` be
an injective linear map (the flat factor, for example the identity of `ℝⁿ⁻ᵏ`). The round
cylinder of radius `R` is `F(p) = (R φ p₁, L p₂)` in the `L²` product `E₁ ⊕₂ E₂`. Put
`R(s) = √(R₀² − 2k s)` and `F_s(p) = (R(s) φ p₁, L p₂)`.

* **Curvature.** For `R = R(s) > 0` the map `R φ` lies on the sphere of radius `R`, so the
  cylinder formula `CylinderProduct.meanCurvatureVector_cylinder` gives
  `H[F_s] = −(k / R²)(R φ x, 0) = −(k / R)(φ x, 0)`
  (`meanCurvatureVector_shrinkingCylinder`). The flat factor adds nothing to `H`.
* **Flow.** The velocity of `s ↦ F_s(x, y) = (R(s) φ x, L y)` is `(R′(s) φ x, 0)`, and
  `R′ = −k / R`. The product formula `CylinderProduct.meanCurvatureVector_prod_linear` reduces
  `H[F_s]` to `(H[R(s) φ], 0)`, and the shrinking-sphere theorem
  `CylinderShrinker.hasDerivAt_shrinkingSphere` gives `d/ds (R(s) φ x) = H[R(s) φ](x)`. Hence
  `∂ₛF_s = H[F_s]` for `2k s < R₀²` (`hasDerivAt_shrinkingCylinder`). The time scale is set by
  `k = dim D₁`, not by `dim (D₁ × D₂)`: the cylinder `S¹(1) × ℝ` becomes extinct at `s = 1/2`,
  like the circle, while the sphere `S²(1)` becomes extinct at `s = 1/4`.
* **Self-similarity.** With extinction time `T = R₀² / (2k)` (here `k ≥ 1`),
  `2(T − s) = R(s)² / k`, so `2(T − s) H[F_s] = −(R(s) φ x, 0)`: twice the time to extinction
  times `H` is minus the normal part `(R(s) φ x, 0)` of the position vector `F_s(x, y)`
  (`selfSimilar_shrinkingCylinder`). Here "extinction" means only that the radius `R(s)`
  collapses at `s = T`; no statement about continuation of the flow is made.
-/

namespace RicciFlow.MeanCurvatureFlow.CylinderFlow

open Filter Topology Module RicciFlow.MeanCurvatureFlow.MeanCurvatureVector

variable {D₁ D₂ E₁ E₂ : Type*} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

omit [FiniteDimensional ℝ D₁] in
/-- Dilating a map by a nonzero constant keeps its differential injective:
`d(c φ)_x = c dφ_x`. -/
theorem injective_fderiv_const_smul {φ : D₁ → E₁} {x : D₁} {c : ℝ} (hc : c ≠ 0)
    (hinj : Function.Injective (fderiv ℝ φ x)) :
    Function.Injective (fderiv ℝ (fun z => c • φ z) x) := by
  have h1 : fderiv ℝ (fun z => c • φ z) x = c • fderiv ℝ φ x :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := φ) c) x
  rw [h1]
  intro u v huv
  exact hinj (smul_right_injective _ hc (by simpa using huv))

/-- **The mean curvature vector of the shrinking cylinder.** Let `φ` lie on the unit sphere near
`x` (`C²`, `dφ_x` injective, `dim E₁ = k + 1` with `k = dim D₁`) and let `L` be linear and
injective. For `2k s < R₀²` the radius `R(s) = √(R₀² − 2k s)` is positive and the cylinder
`F_s(p) = (R(s) φ p₁, L p₂)` has `H = −(k / R(s)) (φ x, 0)` at `(x, y)`, in any basis `b`.
For `k > 0` the vector points to the axis `{0} × E₂` and has length `k / R(s)`; for `k = 0` it
is zero. Positivity of `R(s)` makes `R(s) φ` an immersion at `x` into the sphere of radius
`R(s)` (a chart need not cover the sphere), to which the cylinder formula applies. -/
theorem meanCurvatureVector_shrinkingCylinder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : D₁ → E₁} {L : D₂ →L[ℝ] E₂} {x : D₁} {y : D₂} (hφ : ContDiffAt ℝ 2 φ x)
    (hS : ∀ᶠ z in 𝓝 x, ‖φ z‖ ^ 2 = 1) (hinj : Function.Injective (fderiv ℝ φ x))
    (hdim : finrank ℝ E₁ = finrank ℝ D₁ + 1) (hL : Function.Injective L)
    (b : Basis ι ℝ (D₁ × D₂)) {R₀ s : ℝ} (hs : 2 * (finrank ℝ D₁ : ℝ) * s < R₀ ^ 2) :
    meanCurvatureVector (fun p : D₁ × D₂ =>
        WithLp.toLp 2 (Real.sqrt (R₀ ^ 2 - 2 * (finrank ℝ D₁ : ℝ) * s) • φ p.1, L p.2)) (x, y) b =
      -((finrank ℝ D₁ : ℝ) / Real.sqrt (R₀ ^ 2 - 2 * (finrank ℝ D₁ : ℝ) * s)) •
        WithLp.toLp 2 (φ x, (0 : E₂)) := by
  set c := Real.sqrt (R₀ ^ 2 - 2 * (finrank ℝ D₁ : ℝ) * s) with hc_def
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hSc : ∀ᶠ z in 𝓝 x, ‖c • φ z‖ ^ 2 = c ^ 2 :=
    hS.mono fun z hz => by
      rw [norm_smul, mul_pow, hz, Real.norm_eq_abs, sq_abs, mul_one]
  have h := CylinderProduct.meanCurvatureVector_cylinder (φ := fun z => c • φ z) (L := L)
    (y := y) (hφ.const_smul c) hSc (injective_fderiv_const_smul hc.ne' hinj) hdim hL b
  have e : WithLp.toLp 2 (c • φ x, (0 : E₂)) = c • WithLp.toLp 2 (φ x, (0 : E₂)) := by
    rw [← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  rw [h, e, smul_smul]
  congr 1
  field_simp

/-- **The shrinking cylinder solves mean curvature flow.** With the hypotheses of
`meanCurvatureVector_shrinkingCylinder` and `R(s) = √(R₀² − 2k s)`, `k = dim D₁`, at each time
`s` with `2k s < R₀²` the curve `σ ↦ F_σ(x, y) = (R(σ) φ x, L y)` has velocity equal to the mean
curvature vector of `F_s` at `(x, y)`: `∂ₛF = H[F_s]`. The product formula (which uses
injectivity of `d(R(s) φ)_x = R(s) dφ_x` and of `L`) gives `H[F_s] = (H[R(s) φ], 0)`; the first
component is the velocity of the shrinking sphere, the second is the zero velocity of the fixed
point `L y`. -/
theorem hasDerivAt_shrinkingCylinder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : D₁ → E₁} {L : D₂ →L[ℝ] E₂} {x : D₁} {y : D₂} (hφ : ContDiffAt ℝ 2 φ x)
    (hS : ∀ᶠ z in 𝓝 x, ‖φ z‖ ^ 2 = 1) (hinj : Function.Injective (fderiv ℝ φ x))
    (hdim : finrank ℝ E₁ = finrank ℝ D₁ + 1) (hL : Function.Injective L)
    (b : Basis ι ℝ (D₁ × D₂)) {R₀ s : ℝ} (hs : 2 * (finrank ℝ D₁ : ℝ) * s < R₀ ^ 2) :
    HasDerivAt (fun σ : ℝ =>
        WithLp.toLp 2 (Real.sqrt (R₀ ^ 2 - 2 * (finrank ℝ D₁ : ℝ) * σ) • φ x, L y))
      (meanCurvatureVector (fun p : D₁ × D₂ =>
        WithLp.toLp 2 (Real.sqrt (R₀ ^ 2 - 2 * (finrank ℝ D₁ : ℝ) * s) • φ p.1, L p.2))
        (x, y) b) s := by
  set c := Real.sqrt (R₀ ^ 2 - 2 * (finrank ℝ D₁ : ℝ) * s) with hc_def
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hd := CylinderShrinker.hasDerivAt_shrinkingSphere hφ hS hinj hdim
    (Module.finBasis ℝ D₁) hs
  have hH := CylinderProduct.meanCurvatureVector_prod_linear (φ := fun z => c • φ z) (L := L)
    (y := y) (hφ.const_smul c) (injective_fderiv_const_smul hc.ne' hinj) hL b
    (Module.finBasis ℝ D₁)
  have hP := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.hasFDerivAt.comp_hasDerivAt s
    (hd.prodMk (hasDerivAt_const s (L y)))
  refine hP.congr_deriv ?_
  exact hH.symm

/-- **The shrinking cylinder is self-similar.** With the hypotheses of
`meanCurvatureVector_shrinkingCylinder` and `k = dim D₁ ≥ 1`, let `T = R₀² / (2k)` be the
extinction time, where `R(T) = 0`. For `s < T`,
`2(T − s) H[F_s](x, y) = −(R(s) φ x, 0)`: the mean curvature vector is minus the normal part of
the position vector `F_s(x, y) = (R(s) φ x, L y)`, divided by twice the time to extinction.
The decisive identity is `2(T − s) = R(s)² / k`, which needs `k ≠ 0`; with `k = 0` the factor
on the left is `−2s` in Lean (`R₀² / 0 = 0`) and `H = 0`, so the identity would fail. -/
theorem selfSimilar_shrinkingCylinder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : D₁ → E₁} {L : D₂ →L[ℝ] E₂} {x : D₁} {y : D₂} (hφ : ContDiffAt ℝ 2 φ x)
    (hS : ∀ᶠ z in 𝓝 x, ‖φ z‖ ^ 2 = 1) (hinj : Function.Injective (fderiv ℝ φ x))
    (hdim : finrank ℝ E₁ = finrank ℝ D₁ + 1) (hL : Function.Injective L)
    (hk : 0 < finrank ℝ D₁) (b : Basis ι ℝ (D₁ × D₂)) {R₀ s : ℝ}
    (hs : 2 * (finrank ℝ D₁ : ℝ) * s < R₀ ^ 2) :
    (2 * (R₀ ^ 2 / (2 * (finrank ℝ D₁ : ℝ)) - s)) • meanCurvatureVector (fun p : D₁ × D₂ =>
        WithLp.toLp 2 (Real.sqrt (R₀ ^ 2 - 2 * (finrank ℝ D₁ : ℝ) * s) • φ p.1, L p.2)) (x, y) b =
      -WithLp.toLp 2 (Real.sqrt (R₀ ^ 2 - 2 * (finrank ℝ D₁ : ℝ) * s) • φ x, (0 : E₂)) := by
  rw [meanCurvatureVector_shrinkingCylinder hφ hS hinj hdim hL b hs]
  have hk' : (0 : ℝ) < finrank ℝ D₁ := by exact_mod_cast hk
  set k : ℝ := (finrank ℝ D₁ : ℝ) with hk_def
  set c := Real.sqrt (R₀ ^ 2 - 2 * k * s) with hc_def
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc2 : c ^ 2 = R₀ ^ 2 - 2 * k * s := Real.sq_sqrt (by linarith)
  have hscal : 2 * (R₀ ^ 2 / (2 * k) - s) * -(k / c) = -c := by
    field_simp
    linarith
  have e : WithLp.toLp 2 (c • φ x, (0 : E₂)) = c • WithLp.toLp 2 (φ x, (0 : E₂)) := by
    rw [← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  rw [smul_smul, hscal, e, neg_smul]

end RicciFlow.MeanCurvatureFlow.CylinderFlow
