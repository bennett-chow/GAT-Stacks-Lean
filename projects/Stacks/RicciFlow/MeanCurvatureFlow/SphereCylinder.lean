/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.MeanCurvatureVector
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The mean curvature vector of a sphere

Source: Differential Geometry Stacks Project, Mean Curvature Flow, index (#radius,
#flat-factor, #cylinder-law); cylinders (#verify).

Let `F : D → E` map a finite-dimensional real space `D` (coordinates, `m = dim D`) into a real
inner product space `E`, and suppose `F` is `C²` at `x` and lies on the sphere of radius `r`
about the origin near `x`: `‖F y‖² = r²` for all `y` near `x`. We use the conventions of
`RicciFlow.MeanCurvatureFlow.MeanCurvatureVector`: `A(u, v)` is the normal part of `D²F(x)(u, v)`
and `H = Σᵢⱼ (g⁻¹)ᵢⱼ A(bᵢ, bⱼ)` is the trace of `A` (no factor `1/m`).

* `F x` is normal: differentiating `‖F‖² = r²` once gives `⟨F y, dF_y v⟩ = 0` near `x`.
* `⟨F x, A(u, v)⟩ = -⟨dF u, dF v⟩`: differentiate `⟨F y, dF_y v⟩ = 0` in the direction `u` to get
  `⟨dF u, dF v⟩ + ⟨F x, D²F(u, v)⟩ = 0`; the tangential part of `D²F(u, v)` pairs to zero with the
  normal vector `F x`.
* If `dF_x` is injective, `⟨F x, H⟩ = -m`: in a basis with `dF eᵢ` orthonormal,
  `⟨F x, H⟩ = Σᵢ ⟨F x, A(eᵢ, eᵢ)⟩ = -Σᵢ ‖dF eᵢ‖² = -m`.
* In codimension one (`dim E = m + 1`), when `F x ≠ 0`, the normal line is spanned by `F x`, so
  `H = -(m / r²) F x`. For the unit circle (`m = 1`, `r = 1`) this is `H = -F`: the mean curvature
  vector points to the centre, which is why round spheres shrink under mean curvature flow.

The Lean statement needs no hypothesis `r ≠ 0`, but the geometric reading does. If `F x = 0`,
then `⟨F x, H⟩ = 0 = -m` forces `m = 0`, the empty trace gives `H = 0`, and the zero vector does
not span the normal line; the displayed formula then holds only through Lean's convention
`m / 0 = 0`.
-/

namespace RicciFlow.MeanCurvatureFlow.SphereCylinder

open Filter Topology RicciFlow.MeanCurvatureFlow.MeanCurvatureVector

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [FiniteDimensional ℝ D] in
/-- If `‖F‖² = r²` near `x` and `F` is `C²` at `x`, then `⟨F y, dF_y v⟩ = 0` for all `v` and
all `y` near `x`: this is half the derivative of the constant `‖F‖²`. (`C²` is used only to get
differentiability of `F` near `x`.) -/
theorem eventually_inner_fderiv_eq_zero {F : D → E} {x : D} {r : ℝ}
    (hF : ContDiffAt ℝ 2 F x) (hS : ∀ᶠ y in 𝓝 x, ‖F y‖ ^ 2 = r ^ 2) :
    ∀ᶠ y in 𝓝 x, ∀ v, @inner ℝ E _ (F y) (fderiv ℝ F y v) = 0 := by
  filter_upwards [hF.eventually (by simp), hS.eventually_nhds] with y hy hSy v
  have hd : DifferentiableAt ℝ F y := hy.differentiableAt (by simp)
  have h0 : fderiv ℝ (fun z => ‖F z‖ ^ 2) y = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (hSy : (fun z => ‖F z‖ ^ 2) =ᶠ[𝓝 y] fun _ => r ^ 2)]
    simp
  have h1 := congrArg (· v) (HasFDerivAt.norm_sq hd.hasFDerivAt).fderiv
  rw [h0] at h1
  simp at h1
  linarith

omit [FiniteDimensional ℝ D] in
/-- On a sphere centred at the origin, the position vector `F x` is normal: it lies in the
orthogonal complement of the tangent space `range dF_x`. -/
theorem mem_orthogonal_of_sphere {F : D → E} {x : D} {r : ℝ}
    (hF : ContDiffAt ℝ 2 F x) (hS : ∀ᶠ y in 𝓝 x, ‖F y‖ ^ 2 = r ^ 2) :
    F x ∈ (tangentSpace F x)ᗮ := by
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨w, rfl⟩
  exact (eventually_inner_fderiv_eq_zero hF hS).self_of_nhds w

/-- On a sphere `‖F‖² = r²` near `x`, the second fundamental form pairs with the position
vector as minus the induced metric: `⟨F x, A(u, v)⟩ = -⟨dF u, dF v⟩`. Differentiating
`⟨F y, dF_y v⟩ = 0` (valid near `x`) in direction `u` gives
`⟨dF u, dF v⟩ + ⟨F x, D²F(u, v)⟩ = 0`, and the tangential part of `D²F(u, v)` drops out because
`F x` is normal. `C²` at `x` gives the second derivative. -/
theorem inner_secondFundamentalForm_of_sphere {F : D → E} {x : D} {r : ℝ}
    (hF : ContDiffAt ℝ 2 F x) (hS : ∀ᶠ y in 𝓝 x, ‖F y‖ ^ 2 = r ^ 2) (u v : D) :
    inner ℝ (F x) (secondFundamentalForm F x u v) =
      -inner ℝ (fderiv ℝ F x u) (fderiv ℝ F x v) := by
  have hE := eventually_inner_fderiv_eq_zero hF hS
  have hd : DifferentiableAt ℝ F x := hF.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdv : DifferentiableAt ℝ (fun y => fderiv ℝ F y v) x :=
    hd2.clm_apply (differentiableAt_const v)
  -- the derivative of `y ↦ ⟨F y, dF_y v⟩` vanishes at `x`
  have h0 : fderiv ℝ (fun y => @inner ℝ E _ (F y) (fderiv ℝ F y v)) x = 0 := by
    have : (fun y => @inner ℝ E _ (F y) (fderiv ℝ F y v)) =ᶠ[𝓝 x] fun _ => 0 :=
      hE.mono fun y hy => hy v
    rw [this.fderiv_eq]
    simp
  have h1 := congrArg (· u) h0
  simp only [fderiv_inner_apply ℝ hd hdv, fderiv_clm_apply hd2 (differentiableAt_const v)] at h1
  simp at h1
  -- `F x` is normal, so it pairs to zero with the tangential part
  have hN := mem_orthogonal_of_sphere hF hS
  have hP : @inner ℝ E _ (F x) ((tangentSpace F x).starProjection
      (fderiv ℝ (fderiv ℝ F) x u v)) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _) hN
  simp only [secondFundamentalForm, normalPart, inner_sub_right, hP, sub_zero]
  linarith

open Module in
/-- On a sphere `‖F‖² = r²` near `x`, with `dF_x` injective, `⟨F x, H⟩ = -m`, where
`m = dim D` and `H` is the (untraced-by-`1/m`) mean curvature vector in any basis `b`.
Injectivity gives a basis `e` of `D` with `dF eᵢ` orthonormal (pull back an orthonormal basis of
`range dF_x`); then `H = Σᵢ A(eᵢ, eᵢ)` and each term pairs with `F x` to `-‖dF eᵢ‖² = -1`. -/
theorem inner_meanCurvatureVector_of_sphere {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : D → E} {x : D} {r : ℝ}
    (hF : ContDiffAt ℝ 2 F x) (hS : ∀ᶠ y in 𝓝 x, ‖F y‖ ^ 2 = r ^ 2)
    (hinj : Function.Injective (fderiv ℝ F x)) (b : Basis ι ℝ D) :
    inner ℝ (F x) (meanCurvatureVector F x b) = -(finrank ℝ D : ℝ) := by
  let L : D ≃ₗ[ℝ] tangentSpace F x :=
    LinearEquiv.ofInjective (fderiv ℝ F x : D →ₗ[ℝ] E) hinj
  have hcard : Fintype.card (Fin (finrank ℝ (tangentSpace F x))) = Fintype.card ι := by
    rw [Fintype.card_fin, ← L.finrank_eq, finrank_eq_card_basis b]
  let o := (stdOrthonormalBasis ℝ (tangentSpace F x)).reindex (Fintype.equivOfCardEq hcard)
  let e : Basis ι ℝ D := o.toBasis.map L.symm
  have he : ∀ i, fderiv ℝ F x (e i) = (o i : E) := by
    intro i
    have h := congrArg Subtype.val (L.apply_symm_apply (o i))
    rw [LinearEquiv.ofInjective_apply] at h
    simpa [e] using h
  have hon : Orthonormal ℝ fun i => fderiv ℝ F x (e i) := by
    simp only [he]
    exact o.orthonormal.comp_linearIsometry (tangentSpace F x).subtypeₗᵢ
  rw [meanCurvatureVector_basis_indep F x b e, meanCurvatureVector_eq_sum_of_orthonormal F x e hon,
    inner_sum]
  simp only [inner_secondFundamentalForm_of_sphere hF hS, real_inner_self_eq_norm_sq,
    hon.1, one_pow, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, finrank_eq_card_basis b]

open Module in
/-- A hypersurface in a sphere: if `‖F‖² = r²` near `x`, `dF_x` is injective and
`dim E = dim D + 1 = m + 1`, then `H = -(m / r²) F x`. The normal space has dimension one and
contains `F x`, so `H = c F x`; pairing with `F x` gives `c r² = -m`. The case `F x = 0`
(only possible when `m = 0`) is handled separately, so no hypothesis `r ≠ 0` is needed. -/
theorem meanCurvatureVector_of_sphere_codim_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : D → E} {x : D} {r : ℝ}
    (hF : ContDiffAt ℝ 2 F x) (hS : ∀ᶠ y in 𝓝 x, ‖F y‖ ^ 2 = r ^ 2)
    (hinj : Function.Injective (fderiv ℝ F x)) (hdim : finrank ℝ E = finrank ℝ D + 1)
    (b : Basis ι ℝ D) :
    meanCurvatureVector F x b = -((finrank ℝ D : ℝ) / r ^ 2) • F x := by
  have hH := inner_meanCurvatureVector_of_sphere hF hS hinj b
  have hFx : ‖F x‖ ^ 2 = r ^ 2 := hS.self_of_nhds
  have hN := mem_orthogonal_of_sphere hF hS
  by_cases h0 : F x = 0
  · simp only [h0, inner_zero_left, zero_eq_neg, Nat.cast_eq_zero] at hH
    have : IsEmpty ι := by
      rw [← Fintype.card_eq_zero_iff, ← finrank_eq_card_basis b, hH]
    simp [meanCurvatureVector, h0]
  · have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
    have h1 : finrank ℝ (tangentSpace F x)ᗮ = 1 := by
      have := (tangentSpace F x).finrank_add_finrank_orthogonal
      rw [LinearMap.finrank_range_of_inj hinj, hdim] at this
      omega
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨F x, hN⟩ : (tangentSpace F x)ᗮ)
      (by simpa using h0)).mp h1 ⟨_, meanCurvatureVector_mem_orthogonal F x b⟩
    have hc' : meanCurvatureVector F x b = c • F x := (congrArg Subtype.val hc).symm
    rw [hc', real_inner_smul_right, real_inner_self_eq_norm_sq, hFx] at hH
    have hr : r ^ 2 ≠ 0 := by
      rw [← hFx]
      positivity
    rw [hc']
    rw [← neg_div, ← hH, mul_div_cancel_right₀ c hr]

end RicciFlow.MeanCurvatureFlow.SphereCylinder
