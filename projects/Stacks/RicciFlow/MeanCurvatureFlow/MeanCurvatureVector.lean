/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-! # The mean curvature vector of an immersion in coordinates

Source: Differential Geometry Stacks Project, Mean Curvature Flow, index (#trace, #flow-law);
heat-balls/coordinates (#drift-field).

Let `F : D → E` be a map from a finite-dimensional real normed space `D` (the coordinate
domain) into a real inner product space `E` (flat ambient space), and fix a point `x`.

* The *tangent space* `T = range dF_x`; the *normal part* of `w ∈ E` is `w - P_T w`.
* The *second fundamental form* `A(u, v)` is the normal part of `D²F(x)(u, v)`.
* For a basis `b` of `D`, the *induced metric* is the Gram matrix `gᵢⱼ = ⟨dF bᵢ, dF bⱼ⟩`.
* The *mean curvature vector* is `H = Σᵢⱼ (g⁻¹)ᵢⱼ A(bᵢ, bⱼ)`. It is a trace, with no factor
  `1/m`. (Pages using `H = tr Dν` with `∂ₜX = -Hν` have scalar `H` with `𝐇 = -H ν`.)

Results: `A` and `H` are normal to `T`; `A` is symmetric when `F` is `C²` at `x`; `H` does not
depend on the basis; `H = Σᵢ A(eᵢ, eᵢ)` for a basis with `dF eᵢ` orthonormal; `H` is unchanged
by a linear reparametrization `F ∘ φ`; an affine plane has `H = 0`.

The definitions need no injectivity of `dF_x`. When `dF_x` has a kernel, `g` is singular and
`g⁻¹` is Mathlib's junk inverse, so `H` is `0` and has no geometric trace interpretation. The
orthonormal-frame formula does not apply either: orthonormal images are linearly independent,
so no basis of `D` has orthonormal images under a non-injective `dF_x`. A geometric use should
assume `dF_x` injective. The related development has a related
`secondFundamentalForm` (not merged when this was written); it differentiates `y ↦ ∂_u F(y)`
instead of using `D²F`. The two agree when `F` is `C²` at `x` (`ContDiffAt ℝ 2 F x`): then
differentiating `y ↦ dF_y u` along `v` gives `D²F(x)(v, u)`, and symmetry swaps the slots.
First differentiability near `x` is not enough. For the `C¹` immersion
`F(s, t) = (s, t, s² + |t|^(3/2))` at `0`, differentiating `∂_s F = (1, 0, 2s)` along `s`
gives normal part `(0, 0, 2)`, but `DF` is not differentiable at `0`, so Lean's totalized
`D²F(0)` is `0`.
-/

namespace RicciFlow.MeanCurvatureFlow.MeanCurvatureVector

open Module

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The tangent space `range dF_x ⊆ E` of `F` at `x`. -/
noncomputable abbrev tangentSpace (F : D → E) (x : D) : Submodule ℝ E :=
  LinearMap.range (fderiv ℝ F x : D →ₗ[ℝ] E)

/-- The normal part `w - P_T w` of `w ∈ E`, where `P_T` is the orthogonal projection onto the
tangent space `T = range dF_x`. -/
noncomputable def normalPart (F : D → E) (x : D) (w : E) : E :=
  w - (tangentSpace F x).starProjection w

/-- The second fundamental form `A(u, v)`: the normal part of the second derivative
`D²F(x)(u, v)` (here `fderiv ℝ (fderiv ℝ F) x u v`). It is bilinear in `u, v`. -/
noncomputable def secondFundamentalForm (F : D → E) (x u v : D) : E :=
  normalPart F x (fderiv ℝ (fderiv ℝ F) x u v)

/-- The induced metric in the basis `b`: the Gram matrix `gᵢⱼ = ⟨dF_x bᵢ, dF_x bⱼ⟩`. -/
noncomputable def gram {ι : Type*} (F : D → E) (x : D) (b : Basis ι ℝ D) : Matrix ι ι ℝ :=
  fun i j => @inner ℝ E _ (fderiv ℝ F x (b i)) (fderiv ℝ F x (b j))

/-- The mean curvature vector `H = Σᵢⱼ (g⁻¹)ᵢⱼ A(bᵢ, bⱼ)`, computed in the basis `b`. It is the
trace of `A` with respect to the induced metric, with no factor `1/m`. It does not depend on `b`
(`meanCurvatureVector_basis_indep`). -/
noncomputable def meanCurvatureVector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : D → E) (x : D) (b : Basis ι ℝ D) : E :=
  ∑ i, ∑ j, (gram F x b)⁻¹ i j • secondFundamentalForm F x (b i) (b j)

/-- Equal subspaces have equal orthogonal projections (the instance is a proposition). -/
theorem starProjection_congr {K K' : Submodule ℝ E} [K.HasOrthogonalProjection]
    [K'.HasOrthogonalProjection] (h : K = K') (w : E) :
    K.starProjection w = K'.starProjection w := by
  subst h
  rfl

/-- The pairing `∑ᵢⱼ (G⁻¹)ᵢⱼ Mᵢⱼ = tr(G⁻¹ Mᵀ)` is unchanged when both matrices are replaced by
their congruent matrices `PᵀGP`, `PᵀMP` for an invertible change of basis `P`. -/
theorem sum_inv_mul_congr {ι : Type*} [Fintype ι] [DecidableEq ι] (G M P : Matrix ι ι ℝ)
    (hP : IsUnit P.det) :
    ∑ i, ∑ j, (P.transpose * G * P)⁻¹ i j * (P.transpose * M * P) i j =
      ∑ i, ∑ j, G⁻¹ i j * M i j := by
  have htr : ∀ A B : Matrix ι ι ℝ, ∑ i, ∑ j, A i j * B i j = (A * B.transpose).trace := by
    intro A B
    simp [Matrix.trace, Matrix.mul_apply]
  have hPt : IsUnit P.transpose.det := by rwa [Matrix.det_transpose]
  rw [htr, htr, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  have e : P⁻¹ * (G⁻¹ * P.transpose⁻¹) * (P.transpose * (M.transpose * P)) =
      P⁻¹ * (G⁻¹ * M.transpose) * P := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P.transpose⁻¹ P.transpose, Matrix.nonsing_inv_mul _ hPt,
      Matrix.one_mul]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hP, Matrix.one_mul]

/-- `A(u, v)` is normal: it lies in the orthogonal complement of `range dF_x`. -/
theorem secondFundamentalForm_mem_orthogonal (F : D → E) (x u v : D) :
    secondFundamentalForm F x u v ∈ (tangentSpace F x)ᗮ := by
  exact (tangentSpace F x).sub_starProjection_mem_orthogonal _

/-- `A` is symmetric when `F` is `C²` at `x` (symmetry of second derivatives). -/
theorem secondFundamentalForm_comm {F : D → E} {x : D} (hF : ContDiffAt ℝ 2 F x) (u v : D) :
    secondFundamentalForm F x u v = secondFundamentalForm F x v u := by
  simp only [secondFundamentalForm]
  rw [hF.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u v]

/-- `H` is normal: it is a combination of the normal vectors `A(bᵢ, bⱼ)`. -/
theorem meanCurvatureVector_mem_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : D → E) (x : D) (b : Basis ι ℝ D) :
    meanCurvatureVector F x b ∈ (tangentSpace F x)ᗮ := by
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (secondFundamentalForm_mem_orthogonal F x _ _)

/-- `H` does not depend on the basis. If `c = bP`, then `g_c = Pᵀ g_b P` and the matrix of
`⟨w, A⟩` transforms the same way, so `tr(g⁻¹ Mᵀ)` is unchanged. No injectivity is used. -/
theorem meanCurvatureVector_basis_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : D → E) (x : D) (b c : Basis ι ℝ D) :
    meanCurvatureVector F x b = meanCurvatureVector F x c := by
  apply ext_inner_left ℝ
  intro w
  simp only [meanCurvatureVector, inner_sum, inner_smul_right]
  let β : D →ₗ[ℝ] D →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun u v => @inner ℝ E _ w (secondFundamentalForm F x u v))
    (by intros; simp [secondFundamentalForm, normalPart, inner_sub_right, inner_add_right]; ring)
    (by intros; simp [secondFundamentalForm, normalPart, inner_sub_right, inner_smul_right]; ring)
    (by intros; simp [secondFundamentalForm, normalPart, inner_sub_right, inner_add_right]; ring)
    (by intros; simp [secondFundamentalForm, normalPart, inner_sub_right, inner_smul_right]; ring)
  let γ : D →ₗ[ℝ] D →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun u v => @inner ℝ E _ (fderiv ℝ F x u) (fderiv ℝ F x v))
    (by intros; simp [inner_add_left])
    (by intros; simp [real_inner_smul_left])
    (by intros; simp [inner_add_right])
    (by intros; simp [real_inner_smul_right])
  have key : ∀ a : Basis ι ℝ D,
      ∑ i, ∑ j, (gram F x a)⁻¹ i j * @inner ℝ E _ w (secondFundamentalForm F x (a i) (a j)) =
        ∑ i, ∑ j, (LinearMap.toMatrix₂ a a γ)⁻¹ i j * LinearMap.toMatrix₂ a a β i j := by
    intro a
    have hg : gram F x a = LinearMap.toMatrix₂ a a γ := by
      ext i j
      simp [gram, LinearMap.toMatrix₂_apply, γ]
    simp [hg, LinearMap.toMatrix₂_apply, β]
  rw [key b, key c, ← LinearMap.toMatrix₂_mul_basis_toMatrix b b c c γ,
    ← LinearMap.toMatrix₂_mul_basis_toMatrix b b c c β]
  exact (sum_inv_mul_congr _ _ _
    (Matrix.isUnit_det_of_left_inverse (Basis.toMatrix_mul_toMatrix_flip c b))).symm

/-- In a basis `e` whose images `dF eᵢ` are orthonormal, `g = 1` and `H = Σᵢ A(eᵢ, eᵢ)`.
This is the page's definition of `H`. -/
theorem meanCurvatureVector_eq_sum_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : D → E) (x : D) (e : Basis ι ℝ D) (he : Orthonormal ℝ fun i => fderiv ℝ F x (e i)) :
    meanCurvatureVector F x e = ∑ i, secondFundamentalForm F x (e i) (e i) := by
  have hg : gram F x e = 1 := by
    ext i j
    simp only [gram, Matrix.one_apply]
    exact orthonormal_iff_ite.mp he i j
  rw [meanCurvatureVector, hg, inv_one]
  simp [Matrix.one_apply, ite_smul]

/-- `H` is unchanged by a linear change of coordinates: `F ∘ φ` at `φ⁻¹ x` has the same
mean curvature vector as `F` at `x`. The chain rule gives the same tangent space, Gram matrix
and second fundamental form in the basis `φ b`; then use basis independence. -/
theorem meanCurvatureVector_comp_linearEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : D → E) (x : D) (φ : D ≃L[ℝ] D) (b : Basis ι ℝ D) :
    meanCurvatureVector (F ∘ φ) (φ.symm x) b = meanCurvatureVector F x b := by
  have h1 : ∀ y, fderiv ℝ (F ∘ φ) y = (fderiv ℝ F (φ y)).comp (φ : D →L[ℝ] D) :=
    fun y => φ.comp_right_fderiv
  let Ψ : (D →L[ℝ] E) ≃L[ℝ] (D →L[ℝ] E) :=
    ContinuousLinearEquiv.arrowCongr φ.symm (ContinuousLinearEquiv.refl ℝ E)
  have hΨ : fderiv ℝ (F ∘ φ) = Ψ ∘ fderiv ℝ F ∘ φ := by
    funext y
    rw [h1]
    ext v
    simp [Ψ]
  have h2 : ∀ u v, fderiv ℝ (fderiv ℝ (F ∘ φ)) (φ.symm x) u v =
      fderiv ℝ (fderiv ℝ F) x (φ u) (φ v) := by
    intro u v
    rw [hΨ, Ψ.comp_fderiv, φ.comp_right_fderiv]
    simp [Ψ]
  have h3 : tangentSpace (F ∘ φ) (φ.symm x) = tangentSpace F x := by
    ext w
    simp only [tangentSpace, LinearMap.mem_range, ContinuousLinearMap.coe_coe, h1,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨φ y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨φ.symm y, by simp⟩
  have hP : ∀ w, normalPart (F ∘ φ) (φ.symm x) w = normalPart F x w := by
    intro w
    simp only [normalPart]
    rw [starProjection_congr h3 w]
  have hg : gram (F ∘ φ) (φ.symm x) b = gram F x (b.map φ.toLinearEquiv) := by
    ext i j
    simp [gram, h1]
  calc meanCurvatureVector (F ∘ φ) (φ.symm x) b
      = meanCurvatureVector F x (b.map φ.toLinearEquiv) := by
        simp [meanCurvatureVector, hg, secondFundamentalForm, h2, hP]
    _ = meanCurvatureVector F x b := meanCurvatureVector_basis_indep F x _ b

/-- An affine map `y ↦ p + L y` (a flat plane) has `H = 0`: its second derivative vanishes. -/
theorem meanCurvatureVector_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : E) (L : D →L[ℝ] E) (x : D) (b : Basis ι ℝ D) :
    meanCurvatureVector (fun y => p + L y) x b = 0 := by
  have hd : fderiv ℝ (fun y => p + L y) = fun _ => L := by
    funext y
    rw [fderiv_const_add]
    exact L.fderiv
  simp [meanCurvatureVector, secondFundamentalForm, normalPart, hd]

end RicciFlow.MeanCurvatureFlow.MeanCurvatureVector
