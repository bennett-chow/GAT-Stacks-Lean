/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.LaplaceBeltramiPosition
import RicciFlow.MeanCurvatureFlow.SphereCylinder

/-! # Coordinate functions on a round sphere are eigenfunctions

Source: Differential Geometry Stacks Project, Geometric Analysis, Harmonic functions,
Eigenvalues (#sphere, "The sharp example": on the unit `n`-sphere `λ₁ = n` is attained).

Let `F : D → E` map a finite-dimensional real space `D` (coordinates, `m = dim D`) into a real
inner product space `E`, with `F` of class `C²` at `x`. The Laplace–Beltrami operator `Δ_g` of the
induced metric `gᵢⱼ = ⟨dF bᵢ, dF bⱼ⟩` acts componentwise on maps `u : D → E`
(`RicciFlow.MeanCurvatureFlow.LaplaceBeltramiPosition.laplaceBeltrami`); its sign is the
analyst's one, so on a line it is `u''`.

* **Linearity.** For a continuous linear map `T : E → E` and `u` of class `C²` at `x`,
  `Δ_g (T ∘ u) = T (Δ_g u)`. Indeed `d(T ∘ u) = T ∘ du` near `x`, so the first and second
  coordinate derivatives of `T ∘ u` are `T` applied to those of `u`, and `Δ_g` is built from them
  linearly with coefficients `(g⁻¹)ⁱʲ` and `Γᵢⱼˡ` that depend only on `F`.
* **Eigenfunctions.** Suppose `‖F y‖² = r²` near `x` (a patch of the sphere of radius `r` about
  the origin), `dF_x` is injective and `dim E = m + 1`. For a fixed vector `a ∈ E` the coordinate
  function `f = ⟨F, a⟩` satisfies `Δ_g f = -(m / r²) f`; we state it for the `E`-valued map
  `f a = ⟨F, a⟩ a`. Proof: `Δ_g F = H` (the mean curvature vector, with no factor `1/m`) and
  `H = -(m / r²) F` in codimension one; apply the linear map `v ↦ ⟨v, a⟩ a`. On the unit
  `n`-sphere the eigenvalue is `m / r² = n`. It uses the dimension `m` of the sphere, not the
  ambient dimension `m + 1`.
* **Umbilicity.** Under the same hypotheses the second fundamental form is
  `A(u, v) = -(⟨dF u, dF v⟩ / r²) F x`: when `F x ≠ 0` the normal line is spanned by `F x`, and
  `⟨F x, A(u, v)⟩ = -⟨dF u, dF v⟩`. Pairing with `a` gives the normal part of the Hessian of the
  coordinate function, `⟨A(u, v), a⟩ = -(1/r²) g(u, v) f(x)`, the equation in Obata's theorem.

No hypothesis `r ≠ 0` is needed: if `F x = 0` then `m = 0` and both sides vanish (that zero
case is handled separately from the normal-line argument).
-/

namespace RicciFlow.MeanCurvatureFlow.SphereEigenfunction

open Filter Topology Module RicciFlow.MeanCurvatureFlow.MeanCurvatureVector
  RicciFlow.MeanCurvatureFlow.LaplaceBeltramiPosition RicciFlow.MeanCurvatureFlow.SphereCylinder

/-- The Laplace–Beltrami operator of the induced metric of `F` commutes with a continuous linear
map `T : E → E`: `Δ_g (T ∘ u) = T (Δ_g u)`. The hypothesis that `u` is `C²` at `x` gives
`d(T ∘ u)_y = T ∘ du_y` for `y` near `x` and differentiability of `du` at `x`, hence
`D²(T ∘ u)(x) = T ∘ D²u(x)`. Nothing is assumed of `F`. No separate finite-dimensionality
instance is needed, since the basis `b` has a finite index type. (The originally requested
type, with `[FiniteDimensional ℝ D]`, is kept as an application in the checks.) -/
theorem laplaceBeltrami_clm_comp {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F u : D → E} {x : D}
    (hu : ContDiffAt ℝ 2 u x) (T : E →L[ℝ] E) (b : Basis ι ℝ D) :
    laplaceBeltrami F (fun y => T (u y)) x b = T (laplaceBeltrami F u x b) := by
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  -- first derivative: `d(T ∘ u)_y = T ∘ du_y` near `x`
  have h1 : fderiv ℝ (fun y => T (u y)) =ᶠ[𝓝 x] fun y => T.comp (fderiv ℝ u y) :=
    hd.mono fun y hy => (T.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  have hd2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  -- second derivative: `D²(T ∘ u)(x) = T ∘ D²u(x)`
  have h2 : ∀ v w, fderiv ℝ (fderiv ℝ (fun y => T (u y))) x v w =
      T (fderiv ℝ (fderiv ℝ u) x v w) := by
    intro v w
    have h := ((ContinuousLinearMap.compL ℝ D E E T).hasFDerivAt.comp x hd2.hasFDerivAt).fderiv
    simp only [Function.comp_def, ContinuousLinearMap.compL_apply] at h
    rw [h1.fderiv_eq, h]
    simp
  simp only [laplaceBeltrami, h2, h1.self_of_nhds, ContinuousLinearMap.comp_apply, map_sum,
    map_sub, map_smul]

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Coordinate functions on a sphere are eigenfunctions.** If `‖F y‖² = r²` near `x`, `F` is
`C²` at `x`, `dF_x` is injective and `dim E = dim D + 1 = m + 1`, then for every `a ∈ E` the
coordinate function `⟨F, a⟩` satisfies `Δ_g ⟨F, a⟩ = -(m / r²) ⟨F, a⟩`, stated here for the
`E`-valued map `y ↦ ⟨F y, a⟩ a`. `C²` gives `Δ_g F = H`; the sphere condition, injectivity and
the codimension give `H = -(m / r²) F x`; linearity of `v ↦ ⟨v, a⟩ a` does the rest. On the
unit `n`-sphere the eigenvalue is `n`. -/
theorem laplaceBeltrami_coordinate_of_sphere {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : D → E} {x : D} {r : ℝ}
    (hF : ContDiffAt ℝ 2 F x) (hS : ∀ᶠ y in 𝓝 x, ‖F y‖ ^ 2 = r ^ 2)
    (hinj : Function.Injective (fderiv ℝ F x)) (hdim : finrank ℝ E = finrank ℝ D + 1)
    (b : Basis ι ℝ D) (a : E) :
    laplaceBeltrami F (fun y => inner ℝ (F y) a • a) x b =
      -((finrank ℝ D : ℝ) / r ^ 2) • (inner ℝ (F x) a • a) := by
  -- the linear map `v ↦ ⟨v, a⟩ a`
  let T : E →L[ℝ] E := (innerSL ℝ a).smulRight a
  have hT : ∀ v, T v = inner ℝ v a • a := fun v => by
    simp [T, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm]
  have hfun : (fun y => inner ℝ (F y) a • a) = fun y => T (F y) := by
    funext y
    rw [hT]
  rw [hfun, laplaceBeltrami_clm_comp hF T b, laplaceBeltrami_self_eq_meanCurvatureVector hF b,
    meanCurvatureVector_of_sphere_codim_one hF hS hinj hdim b, map_smul, hT]

/-- **A sphere is totally umbilic.** If `‖F y‖² = r²` near `x`, `F` is `C²` at `x`, `dF_x` is
injective and `dim E = dim D + 1`, then `A(u, v) = -(⟨dF u, dF v⟩ / r²) F x`. Codimension one and
injectivity make the normal space a line; it contains `F x` (sphere condition), so
`A(u, v) = c F x`, and `⟨F x, A(u, v)⟩ = -⟨dF u, dF v⟩` with `‖F x‖² = r²` gives `c`. If
`F x = 0`, then `dim D = 0` and both sides are `0`. -/
theorem secondFundamentalForm_of_sphere_codim_one {F : D → E} {x : D} {r : ℝ}
    (hF : ContDiffAt ℝ 2 F x) (hS : ∀ᶠ y in 𝓝 x, ‖F y‖ ^ 2 = r ^ 2)
    (hinj : Function.Injective (fderiv ℝ F x)) (hdim : finrank ℝ E = finrank ℝ D + 1)
    (u v : D) :
    secondFundamentalForm F x u v =
      -(inner ℝ (fderiv ℝ F x u) (fderiv ℝ F x v) / r ^ 2) • F x := by
  have hA := inner_secondFundamentalForm_of_sphere hF hS u v
  have hFx : ‖F x‖ ^ 2 = r ^ 2 := hS.self_of_nhds
  have hN := mem_orthogonal_of_sphere hF hS
  by_cases h0 : F x = 0
  · -- then `⟨F x, H⟩ = 0 = -m`, so `D = 0`
    have hm := inner_meanCurvatureVector_of_sphere hF hS hinj (Module.finBasis ℝ D)
    simp only [h0, inner_zero_left, zero_eq_neg, Nat.cast_eq_zero] at hm
    have : Subsingleton D := Module.finrank_zero_iff.mp hm
    rw [Subsingleton.elim u 0, h0]
    simp [secondFundamentalForm, normalPart]
  · have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
    have h1 : finrank ℝ (tangentSpace F x)ᗮ = 1 := by
      have := (tangentSpace F x).finrank_add_finrank_orthogonal
      rw [LinearMap.finrank_range_of_inj hinj, hdim] at this
      omega
    -- the normal line is spanned by `F x`, so `A(u, v) = c F x`
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨F x, hN⟩ : (tangentSpace F x)ᗮ)
      (by simpa using h0)).mp h1 ⟨_, secondFundamentalForm_mem_orthogonal F x u v⟩
    have hc' : secondFundamentalForm F x u v = c • F x := (congrArg Subtype.val hc).symm
    rw [hc', real_inner_smul_right, real_inner_self_eq_norm_sq, hFx] at hA
    have hr : r ^ 2 ≠ 0 := by
      rw [← hFx]
      positivity
    have hi : inner ℝ (fderiv ℝ F x u) (fderiv ℝ F x v) = -(c * r ^ 2) := by linarith
    rw [hc', hi, neg_div, neg_neg, mul_div_cancel_right₀ c hr]

end RicciFlow.MeanCurvatureFlow.SphereEigenfunction
