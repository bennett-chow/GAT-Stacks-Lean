/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.CylinderProduct
import RicciFlow.MeanCurvatureFlow.CylinderShrinker
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The mean curvature vector of a product, and the shrinking torus

Source: Differential Geometry Stacks Project, Mean Curvature Flow, heat balls, torus
(#theorem, #motion: "A product of two shrinking circles").

We use the conventions of `RicciFlow.MeanCurvatureFlow.MeanCurvatureVector`: `A(u, v)` is the
normal part of `D²F(u, v)`, `H` is its trace (no factor `1/m`), and mean curvature flow is
`∂ₜF = H`. The target of a product map is the `L²` product `E₁ ⊕₂ E₂ = WithLp 2 (E₁ × E₂)`,
whose inner product is `⟨(a, b), (a', b')⟩ = ⟨a, a'⟩ + ⟨b, b'⟩`.

**Products.** Let `φ : D₁ → E₁` and `ψ : D₂ → E₂` be `C²` at `x` and `y` with injective
differentials, and put `F(p) = (φ p₁, ψ p₂)`. Then
`H_F(x, y) = (H_φ(x), H_ψ(y))` (`meanCurvatureVector_prod`). This extends
`CylinderProduct.meanCurvatureVector_prod_linear`, where the second factor was flat.

* `dF(v) = (dφ v₁, dψ v₂)` and `D²F(u, v) = (D²φ(u₁, v₁), D²ψ(u₂, v₂))`: each factor only sees
  its own variable.
* The tangent space of `F` is `range dφ_x × range dψ_y`. So the projection onto it acts factor
  by factor, and the normal part of `(w₁, w₂)` is `(w₁ − P₁ w₁, w₂ − P₂ w₂)`. Hence
  `A_F(u, v) = (A_φ(u₁, v₁), A_ψ(u₂, v₂))`.
* Choose bases `e₁` of `D₁` and `e₂` of `D₂` whose images under `dφ_x` and `dψ_y` are
  orthonormal (this uses injectivity). Their product is a basis of `D₁ × D₂` whose `dF`-images
  are orthonormal, so `H_F = Σᵢ A_F((e₁ᵢ, 0), (e₁ᵢ, 0)) + Σⱼ A_F((0, e₂ⱼ), (0, e₂ⱼ))
  = (Σᵢ A_φ(e₁ᵢ, e₁ᵢ), 0) + (0, Σⱼ A_ψ(e₂ⱼ, e₂ⱼ)) = (H_φ, H_ψ)`. The two curvatures simply
  sit side by side.

**The shrinking torus.** Write `v θ = (cos θ, sin θ) ∈ ℝ²`. For `0 ≤ e` and `t < 1 − e` put
`a(t) = √(2(1 − e − t))`, `b(t) = √(2(1 + e − t))` (both positive) and
`F_t(θ, ϕ) = (a(t) v θ, b(t) v ϕ) ∈ ℝ² ⊕₂ ℝ²`, a product of two circles of radii `a` and `b`.
Then `∂ₜ F_t(θ, ϕ) = H[F_t](θ, ϕ)` (`hasDerivAt_torus`), so the torus moves by mean curvature
flow. Each circle is a shrinking circle: `a² = 2(1 − e) − 2t`, so `a' = −1/a`, and the circle of
radius `a` has `H = −v/a` (`CylinderShrinker.hasDerivAt_shrinkingSphere` with `m = 1`). By the
product formula the speeds of the two factors simply add up componentwise. The smaller circle
(radius `a`) disappears at `t = 1 − e`.
-/

namespace RicciFlow.MeanCurvatureFlow.ProductMeanCurvature

open Filter Topology Module RicciFlow.MeanCurvatureFlow.MeanCurvatureVector
  RicciFlow.MeanCurvatureFlow.CylinderProduct RicciFlow.MeanCurvatureFlow.CylinderShrinker

variable {D₁ D₂ E₁ E₂ : Type*} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
/-- The derivative of a map acting factor by factor, `p ↦ (f₁ p₁, f₂ p₂)`, into the `L²`
product: if `f₁` has derivative `f₁'` at `q₁` and `f₂` has derivative `f₂'` at `q₂`, the
product map has derivative `v ↦ (f₁' v₁, f₂' v₂)` at `q`. -/
theorem hasFDerivAt_prodMap {f₁ : D₁ → E₁} {f₂ : D₂ → E₂} {f₁' : D₁ →L[ℝ] E₁}
    {f₂' : D₂ →L[ℝ] E₂} {q : D₁ × D₂} (h₁ : HasFDerivAt f₁ f₁' q.1)
    (h₂ : HasFDerivAt f₂ f₂' q.2) :
    HasFDerivAt (fun p : D₁ × D₂ => WithLp.toLp 2 (f₁ p.1, f₂ p.2))
      (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm : E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp
        (f₁'.prodMap f₂')) q :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.hasFDerivAt.comp q
    ((h₁.comp q (hasFDerivAt_fst (p := q))).prodMk (h₂.comp q (hasFDerivAt_snd (p := q))))

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
/-- `dF_q(v) = (dφ_{q₁} v₁, dψ_{q₂} v₂)` for `F(p) = (φ p₁, ψ p₂)`, when `φ` is differentiable
at `q₁` and `ψ` at `q₂`. -/
theorem fderiv_prodMap_apply {φ : D₁ → E₁} {ψ : D₂ → E₂} {q : D₁ × D₂}
    (hφ : DifferentiableAt ℝ φ q.1) (hψ : DifferentiableAt ℝ ψ q.2) (v : D₁ × D₂) :
    fderiv ℝ (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, ψ p.2)) q v =
      WithLp.toLp 2 (fderiv ℝ φ q.1 v.1, fderiv ℝ ψ q.2 v.2) := by
  rw [(hasFDerivAt_prodMap hφ.hasFDerivAt hψ.hasFDerivAt).fderiv]
  rfl

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
/-- The second derivative of `F(p) = (φ p₁, ψ p₂)`:
`D²F_{(x, y)}(u, v) = (D²φ_x(u₁, v₁), D²ψ_y(u₂, v₂))`. `C²` of `φ` at `x` and of `ψ` at `y`
gives differentiability of `φ`, `ψ` nearby and of `dφ`, `dψ` at `x`, `y`. -/
theorem fderiv_fderiv_prodMap_apply {φ : D₁ → E₁} {ψ : D₂ → E₂} {x : D₁} {y : D₂}
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ y) (u v : D₁ × D₂) :
    fderiv ℝ (fderiv ℝ (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, ψ p.2))) (x, y) u v =
      WithLp.toLp 2 (fderiv ℝ (fderiv ℝ φ) x u.1 v.1, fderiv ℝ (fderiv ℝ ψ) y u.2 v.2) := by
  set F := fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, ψ p.2)
  have hF : ContDiffAt ℝ 2 F (x, y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.contDiff.contDiffAt.comp (x, y)
      (hφ.prodMap hψ)
  have hd2F : DifferentiableAt ℝ (fderiv ℝ F) (x, y) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd2φ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd2ψ : DifferentiableAt ℝ (fderiv ℝ ψ) y :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hev : (fun q : D₁ × D₂ => fderiv ℝ F q v) =ᶠ[𝓝 (x, y)]
      fun q => WithLp.toLp 2 (fderiv ℝ φ q.1 v.1, fderiv ℝ ψ q.2 v.2) := by
    have h1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ φ z :=
      (hφ.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
    have h2 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ ψ z :=
      (hψ.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
    filter_upwards [continuousAt_fst.eventually h1, continuousAt_snd.eventually h2]
      with q hq1 hq2
    exact fderiv_prodMap_apply hq1 hq2 v
  have hG := hasFDerivAt_prodMap (q := (x, y))
    (hd2φ.clm_apply (differentiableAt_const v.1)).hasFDerivAt
    (hd2ψ.clm_apply (differentiableAt_const v.2)).hasFDerivAt
  have key : fderiv ℝ (fderiv ℝ F) (x, y) u v = fderiv ℝ (fun q => fderiv ℝ F q v) (x, y) u := by
    rw [fderiv_clm_apply hd2F (differentiableAt_const v)]
    simp
  have key1 : fderiv ℝ (fun z => fderiv ℝ φ z v.1) x u.1 = fderiv ℝ (fderiv ℝ φ) x u.1 v.1 := by
    rw [fderiv_clm_apply hd2φ (differentiableAt_const v.1)]
    simp
  have key2 : fderiv ℝ (fun z => fderiv ℝ ψ z v.2) y u.2 = fderiv ℝ (fderiv ℝ ψ) y u.2 v.2 := by
    rw [fderiv_clm_apply hd2ψ (differentiableAt_const v.2)]
    simp
  rw [key, hev.fderiv_eq, hG.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_prodMap', ContinuousLinearEquiv.coe_coe]
  rw [Prod.map_apply', key1, key2]
  rfl

/-- The normal part, for `F(p) = (φ p₁, ψ p₂)` at `(x, y)`, acts factor by factor:
`normal_F (w₁, w₂) = (normal_φ w₁, normal_ψ w₂)`. The tangent space of `F` is
`range dφ_x × range dψ_y`; `(P₁ w₁, P₂ w₂)` lies in it and `(w₁ − P₁ w₁, w₂ − P₂ w₂)` is
orthogonal to it, since the inner product of the `L²` product is the sum of the factor inner
products. Differentiability of `φ` at `x` and `ψ` at `y` gives the formula for `dF`. -/
theorem normalPart_prodMap {φ : D₁ → E₁} {ψ : D₂ → E₂} {x : D₁} {y : D₂}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ y) (w₁ : E₁) (w₂ : E₂) :
    normalPart (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, ψ p.2)) (x, y) (WithLp.toLp 2 (w₁, w₂)) =
      WithLp.toLp 2 (normalPart φ x w₁, normalPart ψ y w₂) := by
  have hd := fderiv_prodMap_apply (q := (x, y)) hφ hψ
  have hP : (tangentSpace (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, ψ p.2)) (x, y)).starProjection
      (WithLp.toLp 2 (w₁, w₂)) =
        WithLp.toLp 2 ((tangentSpace φ x).starProjection w₁,
          (tangentSpace ψ y).starProjection w₂) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · obtain ⟨a₁, ha₁⟩ := Submodule.starProjection_apply_mem (tangentSpace φ x) w₁
      obtain ⟨a₂, ha₂⟩ := Submodule.starProjection_apply_mem (tangentSpace ψ y) w₂
      refine ⟨(a₁, a₂), ?_⟩
      simp only [ContinuousLinearMap.coe_coe] at ha₁ ha₂ ⊢
      rw [hd, ha₁, ha₂]
    · rintro _ ⟨a, rfl⟩
      simp [hd]
  simp only [normalPart, hP, ← WithLp.toLp_sub, Prod.mk_sub_mk]

/-- The second fundamental form of `F(p) = (φ p₁, ψ p₂)` acts factor by factor:
`A_F(u, v) = (A_φ(u₁, v₁), A_ψ(u₂, v₂))`. -/
theorem secondFundamentalForm_prodMap {φ : D₁ → E₁} {ψ : D₂ → E₂} {x : D₁} {y : D₂}
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ y) (u v : D₁ × D₂) :
    secondFundamentalForm (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, ψ p.2)) (x, y) u v =
      WithLp.toLp 2 (secondFundamentalForm φ x u.1 v.1, secondFundamentalForm ψ y u.2 v.2) := by
  simp only [secondFundamentalForm]
  rw [fderiv_fderiv_prodMap_apply hφ hψ,
    normalPart_prodMap (hφ.differentiableAt (by simp)) (hψ.differentiableAt (by simp))]

/-- **The mean curvature vector of a product.** Let `φ : D₁ → E₁` be `C²` at `x` and
`ψ : D₂ → E₂` be `C²` at `y`, both with injective differentials. Then
`F(p) = (φ p₁, ψ p₂)` into `E₁ ⊕₂ E₂` has mean curvature vector `H_F(x, y) = (H_φ(x), H_ψ(y))`,
each computed in any basis. Injectivity gives bases `e₁`, `e₂` with orthonormal images; their
product is a basis with `dF`-images orthonormal, and `A_F` splits factor by factor
(`secondFundamentalForm_prodMap`); the terms `A_φ(0, 0)` and `A_ψ(0, 0)` vanish. -/
theorem meanCurvatureVector_prod {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {φ : D₁ → E₁} {ψ : D₂ → E₂} {x : D₁}
    {y : D₂} (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ y)
    (hinjφ : Function.Injective (fderiv ℝ φ x)) (hinjψ : Function.Injective (fderiv ℝ ψ y))
    (b : Basis ι ℝ (D₁ × D₂)) (b₁ : Basis ι₁ ℝ D₁) (b₂ : Basis ι₂ ℝ D₂) :
    meanCurvatureVector (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, ψ p.2)) (x, y) b =
      WithLp.toLp 2 (meanCurvatureVector φ x b₁, meanCurvatureVector ψ y b₂) := by
  obtain ⟨e₁, he₁⟩ := exists_basis_orthonormal_image (fderiv ℝ φ x) hinjφ
  obtain ⟨e₂, he₂⟩ := exists_basis_orthonormal_image (fderiv ℝ ψ y) hinjψ
  have hd := fderiv_prodMap_apply (q := (x, y)) (hφ.differentiableAt (by simp))
    (hψ.differentiableAt (by simp))
  have hon : Orthonormal ℝ fun k => fderiv ℝ (fun p : D₁ × D₂ => WithLp.toLp 2 (φ p.1, ψ p.2))
      (x, y) ((e₁.prod e₂) k) := by
    rw [orthonormal_iff_ite]
    have h1 := orthonormal_iff_ite.mp he₁
    have h2 := orthonormal_iff_ite.mp he₂
    rintro (i | i) (j | j) <;>
      simp [hd, h1, h2]
  rw [meanCurvatureVector_eq_sum_of_orthonormal' _ _ b _ hon,
    meanCurvatureVector_eq_sum_of_orthonormal' _ _ b₁ _ he₁,
    meanCurvatureVector_eq_sum_of_orthonormal' _ _ b₂ _ he₂, Fintype.sum_sum_type]
  simp only [secondFundamentalForm_prodMap hφ hψ, Basis.prod_apply_inl_fst,
    Basis.prod_apply_inr_fst, Basis.prod_apply_inl_snd, Basis.prod_apply_inr_snd,
    secondFundamentalForm_zero_zero]
  apply WithLp.ofLp_injective 2
  simp only [WithLp.ofLp_sum, WithLp.ofLp_add]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- The unit circle `θ ↦ (cos θ, sin θ)` in `ℝ²` has velocity `(−sin θ, cos θ)`. -/
theorem hasDerivAt_circle (θ : ℝ) :
    HasDerivAt (fun s : ℝ => !₂[Real.cos s, Real.sin s]) !₂[-Real.sin θ, Real.cos θ] θ := by
  have h : HasDerivAt (fun s : ℝ => ![Real.cos s, Real.sin s]) ![-Real.sin θ, Real.cos θ] θ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using Real.hasDerivAt_cos θ
    · simpa using Real.hasDerivAt_sin θ
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt θ h

/-- The unit circle `v θ = (cos θ, sin θ)` satisfies the hypotheses of the shrinking-sphere
theorem with `m = 1`: it is `C²`, `‖v‖² = 1`, its differential is injective (the velocity
`(−sin θ, cos θ)` is a unit vector), and `dim ℝ² = dim ℝ + 1`. -/
theorem circle_hyps (θ : ℝ) :
    ContDiffAt ℝ 2 (fun s : ℝ => !₂[Real.cos s, Real.sin s]) θ ∧
    (∀ᶠ s in 𝓝 θ, ‖(!₂[Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1) ∧
    Function.Injective (fderiv ℝ (fun s : ℝ => !₂[Real.cos s, Real.sin s]) θ) ∧
    finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ ℝ + 1 := by
  have hnorm : ∀ s : ℝ, ‖(!₂[Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    intro s
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  have hne : (!₂[-Real.sin θ, Real.cos θ] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have h1 : ‖(!₂[-Real.sin θ, Real.cos θ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [Real.sin_sq_add_cos_sq]
    rw [h0, norm_zero] at h1
    norm_num at h1
  refine ⟨?_, Eventually.of_forall hnorm, ?_, by simp⟩
  · have h : ContDiff ℝ 2 (fun s : ℝ => ![Real.cos s, Real.sin s]) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · simpa using Real.contDiff_cos
      · simpa using Real.contDiff_sin
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp h).contDiffAt
  · rw [(hasDerivAt_circle θ).hasFDerivAt.fderiv]
    intro s s' hs
    simpa using smul_left_injective ℝ hne (by simpa using hs)

/-- A circle of radius `|c|` with `c ≠ 0`, `θ ↦ c (cos θ, sin θ)`, is `C²` with injective
differential (`c ≠ 0` is used for injectivity). -/
theorem scaled_circle_hyps {c : ℝ} (hc : c ≠ 0) (θ : ℝ) :
    ContDiffAt ℝ 2 (fun s : ℝ => c • !₂[Real.cos s, Real.sin s]) θ ∧
    Function.Injective (fderiv ℝ (fun s : ℝ => c • !₂[Real.cos s, Real.sin s]) θ) := by
  obtain ⟨hC, -, hinj, -⟩ := circle_hyps θ
  refine ⟨hC.const_smul c, ?_⟩
  have h : HasFDerivAt (fun s : ℝ => c • !₂[Real.cos s, Real.sin s])
      (c • fderiv ℝ (fun s : ℝ => !₂[Real.cos s, Real.sin s]) θ) θ :=
    (hC.differentiableAt (by simp)).hasFDerivAt.const_smul c
  rw [h.fderiv]
  intro s s' hs
  exact hinj (smul_right_injective _ hc hs)

/-- A circle of radius `√(2(r − s))` moves by curve shortening flow for `s < r`: at time `t < r`
the velocity of `s ↦ √(2(r − s)) v θ` is the curvature vector of the circle of radius
`√(2(r − t))`. This is `CylinderShrinker.hasDerivAt_shrinkingSphere` with `m = 1`, initial
radius `r₀ = √(2(r − t))` and time shifted by `t` (so that `r` may be negative). -/
theorem hasDerivAt_shrinkingCircle {ι : Type*} [Fintype ι] [DecidableEq ι] {r t : ℝ}
    (ht : t < r) (b : Basis ι ℝ ℝ) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sqrt (2 * (r - s)) • !₂[Real.cos θ, Real.sin θ])
      (meanCurvatureVector
        (fun s : ℝ => Real.sqrt (2 * (r - t)) • !₂[Real.cos s, Real.sin s]) θ b) t := by
  obtain ⟨hC, hS, hinj, hdim⟩ := circle_hyps θ
  have hr : 0 ≤ 2 * (r - t) := by linarith
  have h := hasDerivAt_shrinkingSphere hC hS hinj hdim b (r₀ := Real.sqrt (2 * (r - t)))
    (t := 0) (by rw [Real.sq_sqrt hr]; linarith)
  have h' := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h)
  have he : ∀ s : ℝ, Real.sqrt (2 * (r - t)) ^ 2 - 2 * (finrank ℝ ℝ : ℝ) * (s - t) =
      2 * (r - s) := by
    intro s
    rw [Real.sq_sqrt hr, finrank_self, Nat.cast_one]
    ring
  have h0 : Real.sqrt (2 * (r - t)) ^ 2 - 2 * (finrank ℝ ℝ : ℝ) * 0 = 2 * (r - t) := by
    rw [Real.sq_sqrt hr]
    ring
  simp only [he, h0] at h'
  exact h'

/-- **The shrinking torus moves by mean curvature flow.** Let `0 ≤ e` and `t < 1 − e`, and put
`a(s) = √(2(1 − e − s))`, `b(s) = √(2(1 + e − s))` and
`F_s(θ, ϕ) = (a(s) (cos θ, sin θ), b(s) (cos ϕ, sin ϕ)) ∈ ℝ² ⊕₂ ℝ²`. Then the velocity of
`s ↦ F_s(θ, ϕ)` at `s = t` is the mean curvature vector of `F_t` at `(θ, ϕ)`, in any basis of
`ℝ²`. The hypotheses make `1 − e − t > 0` and `1 + e − t > 0`, so both radii are positive.
The product formula (`meanCurvatureVector_prod`) splits `H[F_t]` into the curvature vectors of
the two circles, and each circle shrinks by `hasDerivAt_shrinkingCircle`. -/
theorem hasDerivAt_torus {ι : Type*} [Fintype ι] [DecidableEq ι] {e t : ℝ} (he : 0 ≤ e)
    (ht : t < 1 - e) (b : Basis ι ℝ (ℝ × ℝ)) (θ ϕ : ℝ) :
    HasDerivAt
      (fun s : ℝ => WithLp.toLp 2 (Real.sqrt (2 * (1 - e - s)) • !₂[Real.cos θ, Real.sin θ],
        Real.sqrt (2 * (1 + e - s)) • !₂[Real.cos ϕ, Real.sin ϕ]))
      (meanCurvatureVector
        (fun p : ℝ × ℝ => WithLp.toLp 2
          (Real.sqrt (2 * (1 - e - t)) • !₂[Real.cos p.1, Real.sin p.1],
            Real.sqrt (2 * (1 + e - t)) • !₂[Real.cos p.2, Real.sin p.2])) (θ, ϕ) b) t := by
  have ha : Real.sqrt (2 * (1 - e - t)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hb : Real.sqrt (2 * (1 + e - t)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  obtain ⟨hC₁, hinj₁⟩ := scaled_circle_hyps ha θ
  obtain ⟨hC₂, hinj₂⟩ := scaled_circle_hyps hb ϕ
  rw [meanCurvatureVector_prod hC₁ hC₂ hinj₁ hinj₂ b (Basis.singleton Unit ℝ)
    (Basis.singleton Unit ℝ)]
  have h₁ := hasDerivAt_shrinkingCircle (r := 1 - e) (by linarith) (Basis.singleton Unit ℝ) θ
  have h₂ := hasDerivAt_shrinkingCircle (r := 1 + e) (by linarith) (Basis.singleton Unit ℝ) ϕ
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))).symm.hasFDerivAt.comp_hasDerivAt t
    (h₁.prodMk h₂)

end RicciFlow.MeanCurvatureFlow.ProductMeanCurvature
