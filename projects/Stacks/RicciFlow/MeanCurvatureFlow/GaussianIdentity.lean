/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Huisken's pointwise identity for the backward Gaussian

Source: Differential Geometry Stacks Project, mean curvature flow, *Singularities*,
page `singularities/gaussian.html`, sections `#transport` and `#physical`.

Let `E` be a finite-dimensional real inner product space, let `T ⊆ E` be a subspace of dimension
`m`, and let `τ > 0` be the backward time `τ = T₀ - t`. The backward Gaussian of dimension `m` is

  `ρ(y, τ) = (4πτ)^(-m/2) exp(-|y|² / (4τ))`,   `y ∈ E`.

The exponent is `m = dim T`, the dimension of the evolving submanifold, not `dim E`. Its derivatives
are, with `Dρ` the gradient in `y` and `D²ρ` the Hessian,

* `Dρ = -ρ y / (2τ)`;
* `D²ρ(u, v) = ρ (⟨y, u⟩⟨y, v⟩ / (4τ²) - ⟨u, v⟩ / (2τ))`;
* `∂_τ ρ = ρ (|y|² / (4τ²) - m / (2τ))`.

Write `tr_T D²ρ = Σᵢ D²ρ(eᵢ, eᵢ)` for an orthonormal basis `(eᵢ)` of `T`, `P_T` and `P_⊥` for the
orthogonal projections onto `T` and `Tᗮ`, and `y^⊥ = P_⊥ y`. Then
`tr_T D²ρ = ρ (|P_T y|²/(4τ²) - m/(2τ))`; the term `m/(2τ)` cancels the one in `∂_τ ρ` because
the exponent is `dim T`. Since `|y|² = |P_T y|² + |y^⊥|²`, what remains is
`-ρ |y^⊥|² / (4τ²) = -|P_⊥ Dρ|² / ρ`. This gives Huisken's identity (`gaussian_normal_identity`)

  `-∂_τ ρ + tr_T D²ρ + |P_⊥ Dρ|² / ρ = 0`,

and, for every vector `H ∈ Tᗮ`, the completed square (`gaussian_completed_square`)

  `-∂_τ ρ + tr_T D²ρ + 2⟨Dρ, H⟩ - |H|² ρ = -ρ |H + y^⊥ / (2τ)|²`.

In the second identity `H` plays the mean curvature vector; it is normal, so `⟨y, H⟩ = ⟨y^⊥, H⟩`.
The right side is `≤ 0`, which is the pointwise sign in Huisken's monotonicity formula.

All derivatives in the statements are Mathlib's `deriv`, `fderiv` and `gradient`; the explicit
formulas above are proved as `HasDerivAt` and `HasFDerivAt` facts.
-/

open Real
open scoped RealInnerProductSpace

namespace RicciFlow.MeanCurvatureFlow.GaussianIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The backward Gaussian of dimension `m` at backward time `τ`, evaluated at `y ∈ E`:
`ρ(y, τ) = (4πτ)^(-m/2) exp(-|y|² / (4τ))`. For `τ > 0` it is positive and has unit mass on an
`m`-dimensional subspace. The value for `τ ≤ 0` is a junk value and is never used. -/
noncomputable def gaussianDensity (m : ℕ) (τ : ℝ) (y : E) : ℝ :=
  (4 * π * τ) ^ (-(m : ℝ) / 2) * exp (-‖y‖ ^ 2 / (4 * τ))

/-- The spatial derivative of the Gaussian: `Dρ(y) = -(ρ(y)/(2τ)) ⟨y, ·⟩`. This holds for every
real `τ` (for `τ = 0` both sides are junk zeros of the same form). -/
theorem hasFDerivAt_gaussianDensity (m : ℕ) (τ : ℝ) (y : E) :
    HasFDerivAt (gaussianDensity m τ) (-(gaussianDensity m τ y / (2 * τ)) • innerSL ℝ y) y := by
  have h := (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.neg.mul_const (4 * τ)⁻¹).exp).const_mul
    ((4 * π * τ) ^ (-(m : ℝ) / 2))
  have hf : gaussianDensity (E := E) m τ =
      fun x => (4 * π * τ) ^ (-(m : ℝ) / 2) * exp (-‖x‖ ^ 2 * (4 * τ)⁻¹) := by
    funext x
    simp only [gaussianDensity, div_eq_mul_inv]
  rw [hf]
  convert h using 1
  ext u
  simp [div_eq_mul_inv]
  ring

omit [InnerProductSpace ℝ E] in
/-- The backward-time derivative of the Gaussian at `τ > 0`:
`∂_τ ρ = ρ (|y|²/(4τ²) - m/(2τ))`. The hypothesis `τ > 0` makes the base `4πτ` of the real power
nonzero, so the power rule applies. -/
theorem hasDerivAt_gaussianDensity_time (m : ℕ) {τ : ℝ} (hτ : 0 < τ) (y : E) :
    HasDerivAt (fun s => gaussianDensity m s y)
      (gaussianDensity m τ y * (‖y‖ ^ 2 / (4 * τ ^ 2) - m / (2 * τ))) τ := by
  have hb : 4 * π * τ ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s => 4 * π * s) (4 * π * 1) τ := (hasDerivAt_id' τ).const_mul _
  have h2 := h1.rpow_const (p := -(m : ℝ) / 2) (Or.inl hb)
  have h3 : HasDerivAt (fun s => 4 * s) (4 * 1) τ := (hasDerivAt_id' τ).const_mul _
  have h4 := ((hasDerivAt_const τ (-‖y‖ ^ 2)).div h3 (by positivity)).exp
  convert h2.mul h4 using 1
  · funext s
    simp [gaussianDensity]
  rw [Real.rpow_sub_one hb]
  simp only [gaussianDensity, Pi.div_apply]
  field_simp
  ring

/-- The spatial derivative of the Gaussian as a function of the point, from
`hasFDerivAt_gaussianDensity`. -/
theorem fderiv_gaussianDensity (m : ℕ) (τ : ℝ) :
    fderiv ℝ (gaussianDensity (E := E) m τ) =
      fun y => -(gaussianDensity m τ y / (2 * τ)) • innerSL ℝ y := by
  funext y
  exact (hasFDerivAt_gaussianDensity m τ y).fderiv

/-- The gradient of the Gaussian: `∇ρ(y) = -ρ(y) y / (2τ)`. -/
theorem gradient_gaussianDensity [CompleteSpace E] (m : ℕ) (τ : ℝ) (y : E) :
    gradient (gaussianDensity m τ) y = -(gaussianDensity m τ y / (2 * τ)) • y := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_gaussianDensity m τ y using 1
  ext u
  simp [InnerProductSpace.toDual_apply_apply]

/-- The real inner product `(u, v) ↦ ⟪u, v⟫` as a continuous bilinear map. Over `ℝ` the
conjugate-linear map `innerSL ℝ` is linear, and this records it with the linear type. -/
noncomputable def realInnerCLM : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

/-- `realInnerCLM u v = ⟪u, v⟫`. -/
@[simp] theorem realInnerCLM_apply (u v : E) : realInnerCLM u v = ⟪u, v⟫ := rfl

/-- The Hessian of the Gaussian as the derivative of `Dρ`:
`D²ρ(y) = -(ρ/(2τ)) ⟨·, ·⟩ + (ρ/(4τ²)) ⟨y, ·⟩ ⟨y, ·⟩`. It comes from the product rule applied to
`Dρ(y) = -(ρ(y)/(2τ)) ⟨y, ·⟩`. -/
theorem hasFDerivAt_fderiv_gaussianDensity (m : ℕ) (τ : ℝ) (y : E) :
    HasFDerivAt (fderiv ℝ (gaussianDensity m τ))
      (-(gaussianDensity m τ y / (2 * τ)) • realInnerCLM
        + (gaussianDensity m τ y / (4 * τ ^ 2)) • (innerSL ℝ y).smulRight (innerSL ℝ y)) y := by
  rw [fderiv_gaussianDensity]
  have h := ((hasFDerivAt_gaussianDensity m τ y).mul_const (2 * τ)⁻¹).neg.smul
    realInnerCLM.hasFDerivAt
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
  · ext v
    simp [div_eq_mul_inv]
  · ext u v
    simp [div_eq_mul_inv]
    ring

/-- The Hessian of the Gaussian on two vectors:
`D²ρ(y)(u, v) = ρ (⟨y, u⟩⟨y, v⟩/(4τ²) - ⟨u, v⟩/(2τ))`. -/
theorem fderiv_fderiv_gaussianDensity_apply (m : ℕ) (τ : ℝ) (y u v : E) :
    fderiv ℝ (fderiv ℝ (gaussianDensity m τ)) y u v =
      gaussianDensity m τ y * (⟪y, u⟫ * ⟪y, v⟫ / (4 * τ ^ 2) - ⟪u, v⟫ / (2 * τ)) := by
  rw [(hasFDerivAt_fderiv_gaussianDensity m τ y).fderiv]
  simp
  ring

/-- The trace of the Hessian over a subspace `T`, computed in any orthonormal basis `b` of `T`:
`Σᵢ D²ρ(bᵢ, bᵢ) = ρ (|P_T y|²/(4τ²) - dim T/(2τ))`. Parseval's identity in `T` turns
`Σᵢ ⟨y, bᵢ⟩²` into `|P_T y|²`, and `|bᵢ| = 1` turns `Σᵢ ⟨bᵢ, bᵢ⟩` into `dim T`. Here `m` is
arbitrary; the cancellation in the main identities needs `m = dim T`. -/
theorem trace_hessian_gaussianDensity [FiniteDimensional ℝ E] (T : Submodule ℝ E) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ T) (m : ℕ) (τ : ℝ) (y : E) :
    ∑ i, fderiv ℝ (fderiv ℝ (gaussianDensity m τ)) y (b i) (b i) =
      gaussianDensity m τ y * (‖T.starProjection y‖ ^ 2 / (4 * τ ^ 2)
        - Module.finrank ℝ T / (2 * τ)) := by
  have hinner : ∀ i, ⟪y, (b i : E)⟫ = ⟪T.orthogonalProjectionOnto y, b i⟫ := fun i => by
    rw [real_inner_comm, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      real_inner_comm]
  have hself : ∀ i, ⟪(b i : E), (b i : E)⟫ = 1 := fun i => by
    rw [← Submodule.coe_inner, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have hsq : ∑ i, ⟪y, (b i : E)⟫ ^ 2 = ‖T.starProjection y‖ ^ 2 := by
    simp_rw [hinner, b.sum_sq_inner_left, Submodule.starProjection_apply, Submodule.norm_coe]
  have hcard : (Fintype.card ι : ℝ) = Module.finrank ℝ T := by
    rw [Module.finrank_eq_card_basis b.toBasis]
  simp_rw [fderiv_fderiv_gaussianDensity_apply, hself, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← sq, ← Finset.sum_div, hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  ring

/-- **Huisken's identity: the normal Hessian correction vanishes.** For a subspace `T` of
dimension `m`, an orthonormal basis `b` of `T`, backward time `τ > 0` and the Gaussian
`ρ = (4πτ)^(-m/2) exp(-|y|²/(4τ))`,
`-∂_τ ρ + tr_T D²ρ + |P_⊥ Dρ|² / ρ = 0`.
The time derivative contributes `-ρ |y|²/(4τ²) + ρ m/(2τ)`, the trace `ρ |P_T y|²/(4τ²) -
ρ m/(2τ)` and the last term `ρ |y^⊥|²/(4τ²)`; Pythagoras closes the sum. The hypothesis `τ > 0` is
used for the time derivative and for `ρ > 0`. -/
theorem gaussian_normal_identity [FiniteDimensional ℝ E] (T : Submodule ℝ E) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ T) {τ : ℝ} (hτ : 0 < τ) (y : E) :
    -deriv (fun s => gaussianDensity (Module.finrank ℝ T) s y) τ
      + ∑ i, fderiv ℝ (fderiv ℝ (gaussianDensity (Module.finrank ℝ T) τ)) y (b i) (b i)
      + ‖Tᗮ.starProjection (gradient (gaussianDensity (Module.finrank ℝ T) τ) y)‖ ^ 2
        / gaussianDensity (Module.finrank ℝ T) τ y = 0 := by
  have hρ : 0 < gaussianDensity (Module.finrank ℝ T) τ y := by
    unfold gaussianDensity
    positivity
  have hpy := Submodule.norm_sq_eq_add_norm_sq_projection y T
  simp only [← Submodule.norm_coe, ← Submodule.starProjection_apply] at hpy
  rw [(hasDerivAt_gaussianDensity_time _ hτ y).deriv, trace_hessian_gaussianDensity T b,
    gradient_gaussianDensity, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hpy]
  field_simp
  ring

/-- **Huisken's completed square.** For a subspace `T` of dimension `m`, an orthonormal basis
`b` of `T`, `τ > 0` and a normal vector `H ∈ Tᗮ`,
`-∂_τ ρ + tr_T D²ρ + 2⟨Dρ, H⟩ - |H|² ρ = -ρ |H + y^⊥/(2τ)|²`, with `y^⊥ = P_⊥ y`.
The first two terms give `-ρ |y^⊥|²/(4τ²)` as in `gaussian_normal_identity`, and
`2⟨Dρ, H⟩ = -ρ ⟨y, H⟩/τ = -ρ ⟨y^⊥, H⟩/τ` because `H` is normal (this is where `H ∈ Tᗮ` is used). -/
theorem gaussian_completed_square [FiniteDimensional ℝ E] (T : Submodule ℝ E) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ T) {τ : ℝ} (hτ : 0 < τ) (y H : E) (hH : H ∈ Tᗮ) :
    -deriv (fun s => gaussianDensity (Module.finrank ℝ T) s y) τ
      + ∑ i, fderiv ℝ (fderiv ℝ (gaussianDensity (Module.finrank ℝ T) τ)) y (b i) (b i)
      + 2 * ⟪gradient (gaussianDensity (Module.finrank ℝ T) τ) y, H⟫
      - ‖H‖ ^ 2 * gaussianDensity (Module.finrank ℝ T) τ y
      = -gaussianDensity (Module.finrank ℝ T) τ y
          * ‖H + (2 * τ)⁻¹ • Tᗮ.starProjection y‖ ^ 2 := by
  have hpy := Submodule.norm_sq_eq_add_norm_sq_projection y T
  simp only [← Submodule.norm_coe, ← Submodule.starProjection_apply] at hpy
  have hyH : ⟪y, H⟫ = ⟪Tᗮ.starProjection y, H⟫ := by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hH]
  rw [(hasDerivAt_gaussianDensity_time _ hτ y).deriv, trace_hessian_gaussianDensity T b,
    gradient_gaussianDensity, real_inner_smul_left, hyH, norm_add_sq_real, real_inner_smul_right,
    real_inner_comm H, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hpy]
  field_simp
  ring

end RicciFlow.MeanCurvatureFlow.GaussianIdentity
