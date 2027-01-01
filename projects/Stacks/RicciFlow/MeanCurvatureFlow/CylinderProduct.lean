/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.SphereCylinder
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The mean curvature vector of a cylinder

Source: Differential Geometry Stacks Project, Mean Curvature Flow, index (#radius,
#flat-factor, #cylinder-law); cylinders (#verify).

Let `φ : D₁ → E₁` be a `C²` map with injective differential at `x`, and let `L : D₂ → E₂` be an
injective linear map (a flat factor; for example the identity of `ℝⁿ⁻ᵏ`). The product map is
`F(p) = (φ p₁, L p₂)` from `D₁ × D₂` into the `L²` product `E₁ ⊕₂ E₂ = WithLp 2 (E₁ × E₂)`,
whose inner product is the sum `⟨(a, b), (a', b')⟩ = ⟨a, a'⟩ + ⟨b, b'⟩` of the factor inner
products. We use the conventions of `RicciFlow.MeanCurvatureFlow.MeanCurvatureVector`: `A(u, v)`
is the normal part of `D²F(u, v)` and `H` is its trace (no factor `1/m`).

* `D²F(u, v) = (D²φ(u₁, v₁), 0)`, since the second factor is linear.
* The tangent space of `F` is `range dφ_x × range L`, so the normal part of `(w, 0)` is
  `(w − P w, 0)` with `P` the projection onto `range dφ_x`. Hence `A_F(u, v) = (A_φ(u₁, v₁), 0)`.
* Pick bases `e₁` of `D₁` and `e₂` of `D₂` with `dφ e₁ᵢ` and `L e₂ⱼ` orthonormal (injectivity is
  used here). Their product is a basis of `D₁ × D₂` with `dF`-images orthonormal, and
  `H_F = Σᵢ A_F((e₁ᵢ, 0), (e₁ᵢ, 0)) + Σⱼ A_F((0, e₂ⱼ), (0, e₂ⱼ)) = (H_φ, 0)`: the flat factor
  contributes nothing (`meanCurvatureVector_prod_linear`).
* If moreover `‖φ‖² = r²` near `x` and `dim E₁ = dim D₁ + 1 = k + 1`, the sphere computation gives
  `H_φ = −(k / r²) φ x`, so the cylinder `Sᵏ(r) × ℝⁿ⁻ᵏ` has `H = −(k / r²)(φ x, 0)`
  (`meanCurvatureVector_cylinder`). With `r² = 2k` this is `2H = −(φ x, 0)`, the self-shrinker
  equation for the cylinder.
-/

namespace RicciFlow.MeanCurvatureFlow.CylinderProduct

open Filter Topology Module RicciFlow.MeanCurvatureFlow.MeanCurvatureVector

variable {D₁ D₂ E₁ E₂ : Type*} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- An injective linear map `T : D → E` into an inner product space has a basis `e` of `D`,
indexed by `Fin (dim D)`, whose images `T eᵢ` are orthonormal: pull back an orthonormal basis
of `range T` along the isomorphism `D ≃ range T` given by injectivity. -/
theorem exists_basis_orthonormal_image {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : D →L[ℝ] E) (hT : Function.Injective T) :
    ∃ e : Basis (Fin (finrank ℝ D)) ℝ D, Orthonormal ℝ fun i => T (e i) := by
  let L : D ≃ₗ[ℝ] LinearMap.range (T : D →ₗ[ℝ] E) := LinearEquiv.ofInjective _ hT
  let o := (stdOrthonormalBasis ℝ (LinearMap.range (T : D →ₗ[ℝ] E))).reindex
    (finCongr L.finrank_eq.symm)
  refine ⟨o.toBasis.map L.symm, ?_⟩
  have he : ∀ i, T ((o.toBasis.map L.symm) i) = (o i : E) := by
    intro i
    have h := congrArg Subtype.val (L.apply_symm_apply (o i))
    rw [LinearEquiv.ofInjective_apply] at h
    simpa using h
  simp only [he]
  exact o.orthonormal.comp_linearIsometry (LinearMap.range (T : D →ₗ[ℝ] E)).subtypeₗᵢ

/-- `H` computed in any basis `b` equals `Σₖ A(eₖ, eₖ)` for any basis `e` (possibly with a
different index type) whose images `dF eₖ` are orthonormal. This combines basis independence
with the orthonormal-frame formula. -/
theorem meanCurvatureVector_eq_sum_of_orthonormal' {D E : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [FiniteDimensional ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : D → E) (x : D) (b : Basis ι ℝ D) (e : Basis κ ℝ D)
    (he : Orthonormal ℝ fun k => fderiv ℝ F x (e k)) :
    meanCurvatureVector F x b = ∑ k, secondFundamentalForm F x (e k) (e k) := by
  let σ : ι ≃ κ := b.indexEquiv e
  have he' : Orthonormal ℝ fun i => fderiv ℝ F x ((e.reindex σ.symm) i) := by
    simpa [Function.comp_def] using he.comp σ σ.injective
  rw [meanCurvatureVector_basis_indep F x b (e.reindex σ.symm),
    meanCurvatureVector_eq_sum_of_orthonormal F x _ he']
  simp only [Basis.reindex_apply, Equiv.symm_symm]
  exact Equiv.sum_comp σ (fun k => secondFundamentalForm F x (e k) (e k))

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
/-- The first derivative of the product map `F(p) = (φ p₁, L p₂)` at a point `q` where `φ` has
derivative `φ'`: `dF_q(v) = (φ' v₁, L v₂)` (as an element of the `L²` product). -/
theorem hasFDerivAt_prod {φ : D₁ → E₁} {φ' : D₁ →L[ℝ] E₁} (L : D₂ →L[ℝ] E₂) {q : D₁ × D₂}
    (hφ : HasFDerivAt φ φ' q.1) :
    HasFDerivAt (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, L p.2))
      (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm : E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp
        (φ'.prodMap L)) q :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.hasFDerivAt.comp q
    ((hφ.comp q (hasFDerivAt_fst (p := q))).prodMk
      (L.hasFDerivAt.comp q (hasFDerivAt_snd (p := q))))

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
/-- `dF_q(v) = (dφ_{q₁} v₁, L v₂)` when `φ` is differentiable at `q₁`. -/
theorem fderiv_prod_apply {φ : D₁ → E₁} (L : D₂ →L[ℝ] E₂) {q : D₁ × D₂}
    (hφ : DifferentiableAt ℝ φ q.1) (v : D₁ × D₂) :
    fderiv ℝ (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, L p.2)) q v =
      WithLp.toLp 2 (fderiv ℝ φ q.1 v.1, L v.2) := by
  rw [(hasFDerivAt_prod L hφ.hasFDerivAt).fderiv]
  rfl

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
/-- The second derivative of the product map: `D²F_{(x, y)}(u, v) = (D²φ_x(u₁, v₁), 0)`; the
linear factor `L` has zero second derivative. `C²` of `φ` at `x` gives differentiability of
`φ` near `x` and of `dφ` at `x`. -/
theorem fderiv_fderiv_prod_apply {φ : D₁ → E₁} (L : D₂ →L[ℝ] E₂) {x : D₁} (y : D₂)
    (hφ : ContDiffAt ℝ 2 φ x) (u v : D₁ × D₂) :
    fderiv ℝ (fderiv ℝ (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, L p.2))) (x, y) u v =
      WithLp.toLp 2 (fderiv ℝ (fderiv ℝ φ) x u.1 v.1, (0 : E₂)) := by
  set F := fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, L p.2)
  have hF : ContDiffAt ℝ 2 F (x, y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.contDiff.contDiffAt.comp (x, y)
      (hφ.prodMap L.contDiff.contDiffAt)
  have hd2F : DifferentiableAt ℝ (fderiv ℝ F) (x, y) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hψ : HasFDerivAt (fun z => fderiv ℝ φ z v.1)
      (fderiv ℝ (fun z => fderiv ℝ φ z v.1) x) x :=
    (hd2.clm_apply (differentiableAt_const v.1)).hasFDerivAt
  have hev : (fun q : D₁ × D₂ => fderiv ℝ F q v) =ᶠ[𝓝 (x, y)]
      fun q => WithLp.toLp 2 (fderiv ℝ φ q.1 v.1, L v.2) := by
    have h1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ φ z :=
      (hφ.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
    filter_upwards [continuousAt_fst.eventually h1] with q hq
    exact fderiv_prod_apply L hq v
  have hG : HasFDerivAt (fun q : D₁ × D₂ => WithLp.toLp 2 (fderiv ℝ φ q.1 v.1, L v.2))
      (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm :
        E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp
        (((fderiv ℝ (fun z => fderiv ℝ φ z v.1) x).comp
          (ContinuousLinearMap.fst ℝ D₁ D₂)).prod 0)) (x, y) :=
    have h1 : HasFDerivAt (fun q : D₁ × D₂ => fderiv ℝ φ q.1 v.1)
        ((fderiv ℝ (fun z => fderiv ℝ φ z v.1) x).comp (ContinuousLinearMap.fst ℝ D₁ D₂))
        (x, y) :=
      HasFDerivAt.comp (x, y) (g := fun z => fderiv ℝ φ z v.1) hψ hasFDerivAt_fst
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.hasFDerivAt.comp (x, y)
      (h1.prodMk (hasFDerivAt_const (L v.2) (x, y)))
  have key : fderiv ℝ (fderiv ℝ F) (x, y) u v = fderiv ℝ (fun q => fderiv ℝ F q v) (x, y) u := by
    rw [fderiv_clm_apply hd2F (differentiableAt_const v)]
    simp
  have key2 : fderiv ℝ (fun z => fderiv ℝ φ z v.1) x u.1 = fderiv ℝ (fderiv ℝ φ) x u.1 v.1 := by
    rw [fderiv_clm_apply hd2 (differentiableAt_const v.1)]
    simp
  rw [key, hev.fderiv_eq, hG.fderiv]
  simp [key2]

/-- The second fundamental form vanishes when one argument is zero (it is bilinear). -/
theorem secondFundamentalForm_zero_zero {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : D → E) (x : D) :
    secondFundamentalForm F x 0 0 = 0 := by
  simp [secondFundamentalForm, normalPart]

/-- The normal part, for the product map `F(p) = (φ p₁, L p₂)` at `(x, y)`, of a vector `(w, 0)`
in the first factor is `(w − P w, 0)`, where `P` projects onto `range dφ_x`. The tangent space of
`F` is `range dφ_x × range L`; `(P w, 0)` lies in it and `(w − P w, 0)` is orthogonal to it.
Differentiability of `φ` at `x` gives the formula for `dF`. -/
theorem normalPart_prod {φ : D₁ → E₁} (L : D₂ →L[ℝ] E₂) {x : D₁} (y : D₂)
    (hφ : DifferentiableAt ℝ φ x) (w : E₁) :
    normalPart (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, L p.2)) (x, y)
        (WithLp.toLp 2 (w, (0 : E₂))) = WithLp.toLp 2 (normalPart φ x w, (0 : E₂)) := by
  have hd := fderiv_prod_apply L (q := (x, y)) hφ
  have hP : (tangentSpace (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, L p.2)) (x, y)).starProjection
      (WithLp.toLp 2 (w, (0 : E₂))) =
        WithLp.toLp 2 ((tangentSpace φ x).starProjection w, (0 : E₂)) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · obtain ⟨a, ha⟩ := Submodule.starProjection_apply_mem (tangentSpace φ x) w
      refine ⟨(a, 0), ?_⟩
      simp only [ContinuousLinearMap.coe_coe] at ha ⊢
      rw [hd, ha, map_zero]
    · rintro _ ⟨a, rfl⟩
      simp [hd]
  simp only [normalPart, hP, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]

/-- The second fundamental form of the product map is that of `φ` in the first factor:
`A_F(u, v) = (A_φ(u₁, v₁), 0)`. -/
theorem secondFundamentalForm_prod {φ : D₁ → E₁} (L : D₂ →L[ℝ] E₂) {x : D₁} (y : D₂)
    (hφ : ContDiffAt ℝ 2 φ x) (u v : D₁ × D₂) :
    secondFundamentalForm (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, L p.2)) (x, y) u v =
      WithLp.toLp 2 (secondFundamentalForm φ x u.1 v.1, (0 : E₂)) := by
  simp only [secondFundamentalForm]
  rw [fderiv_fderiv_prod_apply L y hφ, normalPart_prod L y (hφ.differentiableAt (by simp))]

/-- **The flat factor contributes nothing.** For `F(p) = (φ p₁, L p₂)` with `φ` `C²` and `dφ_x`
injective and `L` linear and injective, the mean curvature vector of `F` at `(x, y)` is
`(H_φ, 0)`, where `H_φ` is the mean curvature vector of `φ` at `x` (each computed in any basis).
Injectivity of `dφ_x` and of `L` gives bases `e₁`, `e₂` with orthonormal images; their product
is a basis of `D₁ × D₂` with `dF`-images orthonormal in the `L²` product, and the terms from `e₂`
are `A_F((0, e₂ⱼ), (0, e₂ⱼ)) = (A_φ(0, 0), 0) = 0`. -/
theorem meanCurvatureVector_prod_linear {ι ι₁ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] {φ : D₁ → E₁} {L : D₂ →L[ℝ] E₂} {x : D₁} {y : D₂}
    (hφ : ContDiffAt ℝ 2 φ x) (hinj : Function.Injective (fderiv ℝ φ x))
    (hL : Function.Injective L) (b : Basis ι ℝ (D₁ × D₂)) (b₁ : Basis ι₁ ℝ D₁) :
    meanCurvatureVector (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, L p.2)) (x, y) b =
      WithLp.toLp 2 (meanCurvatureVector φ x b₁, (0 : E₂)) := by
  obtain ⟨e₁, he₁⟩ := exists_basis_orthonormal_image (fderiv ℝ φ x) hinj
  obtain ⟨e₂, he₂⟩ := exists_basis_orthonormal_image L hL
  have hd := fderiv_prod_apply L (q := (x, y)) (hφ.differentiableAt (by simp))
  have hon : Orthonormal ℝ fun k => fderiv ℝ (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, L p.2))
      (x, y) ((e₁.prod e₂) k) := by
    rw [orthonormal_iff_ite]
    have h1 := orthonormal_iff_ite.mp he₁
    have h2 := orthonormal_iff_ite.mp he₂
    rintro (i | i) (j | j) <;>
      simp [hd, h1, h2]
  rw [meanCurvatureVector_eq_sum_of_orthonormal' _ _ b _ hon,
    meanCurvatureVector_eq_sum_of_orthonormal' _ _ b₁ _ he₁, Fintype.sum_sum_type]
  simp only [secondFundamentalForm_prod L y hφ, Basis.prod_apply_inl_fst,
    Basis.prod_apply_inr_fst, secondFundamentalForm_zero_zero]
  apply WithLp.ofLp_injective 2
  simp only [WithLp.ofLp_sum, WithLp.ofLp_add]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- **The mean curvature vector of a cylinder.** Let `φ : D₁ → E₁` be `C²` at `x` with `dφ_x`
injective, lying on the sphere `‖φ‖² = r²` near `x`, with `dim E₁ = dim D₁ + 1 = k + 1`, and let
`L : D₂ → E₂` be linear and injective. Then `F(p) = (φ p₁, L p₂)` into `E₁ ⊕₂ E₂` has
`H = -(k / r²) (φ x, 0)` at `(x, y)`, in any basis. Here `H` is the trace of the second
fundamental form (no `1/m`), pointing towards the axis `{0} × E₂`. The product formula reduces
this to `H_φ`, and the sphere computation gives `H_φ = -(k / r²) φ x`. -/
theorem meanCurvatureVector_cylinder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : D₁ → E₁} {L : D₂ →L[ℝ] E₂} {x : D₁} {y : D₂} {r : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hS : ∀ᶠ z in 𝓝 x, ‖φ z‖ ^ 2 = r ^ 2)
    (hinj : Function.Injective (fderiv ℝ φ x)) (hdim : finrank ℝ E₁ = finrank ℝ D₁ + 1)
    (hL : Function.Injective L) (b : Basis ι ℝ (D₁ × D₂)) :
    meanCurvatureVector (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, L p.2)) (x, y) b =
      -((finrank ℝ D₁ : ℝ) / r ^ 2) • WithLp.toLp 2 (φ x, (0 : E₂)) := by
  rw [meanCurvatureVector_prod_linear hφ hinj hL b (Module.finBasis ℝ D₁),
    SphereCylinder.meanCurvatureVector_of_sphere_codim_one hφ hS hinj hdim, ← WithLp.toLp_smul,
    Prod.smul_mk, smul_zero]

end RicciFlow.MeanCurvatureFlow.CylinderProduct
