/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.MeanCurvatureVector

/-! # The mean curvature vector does not depend on the labels

Source: Differential Geometry Stacks Project, Mean Curvature Flow, short-time/labels (#change).

Let `F : D → E` be a map from a finite-dimensional real normed space `D` (coordinates, or
labels) into a real inner product space `E`, and let `φ : D' → D` be a change of labels. Assume
`φ` is `C²` at `x`, `F` is `C²` at `φ x` and `dφ_x` is invertible. The page says that normal
projection and tracing give `H_{F ∘ φ} = H_F ∘ φ`. In coordinates this is three statements.

* Second-order chain rule (`fderiv_fderiv_comp`): if `F` is `C²` at `φ x` and `φ` is `C²`
  at `x`, then for all `u, v`
  `D²(F ∘ φ)(x)(u, v) = D²F(φ x)(dφ_x u, dφ_x v) + dF_{φ x}(D²φ(x)(u, v))`.
  The second term is the one involving second derivatives of `φ`.
* Tangency of that term (`secondFundamentalForm_comp`): when `dφ_x` is onto, `F ∘ φ` and `F`
  have the same tangent space `range dF_{φ x}` (`tangentSpace_comp`). The extra term
  `dF_{φ x}(D²φ(x)(u, v))` lies in it, so normal projection removes it:
  `A_{F ∘ φ}(x)(u, v) = A_F(φ x)(dφ_x u, dφ_x v)`.
* Invariance (`meanCurvatureVector_comp`): when `dφ_x` is bijective, the Gram matrix of `F ∘ φ`
  in a basis `b'` of `D'` is the Gram matrix of `F` in the basis `dφ_x b'` of `D`. Tracing the
  previous identity and using basis independence gives `H_{F ∘ φ}(x) = H_F(φ x)`.

Here `H = Σᵢⱼ (g⁻¹)ᵢⱼ A(bᵢ, bⱼ)` is the coordinate mean curvature vector of
`RicciFlow.MeanCurvatureFlow.MeanCurvatureVector` (a trace, with no factor `1/m`). This extends
`meanCurvatureVector_comp_linearEquiv`, which treats linear changes of labels only.

The full second derivative is not invariant: for the unit circle `F θ = (cos θ, sin θ)` and
`φ s = s + s²/2` at `0`, `(F ∘ φ)''(0) - F''(0) = F'(0) = (0, 1)`, a tangent vector. Invertibility
of `dφ_x` is needed: for `φ s = s³` at `0`, `(F ∘ φ)'(0) = 0`, the Gram matrix is `0` and the
junk inverse gives `H_{F ∘ φ}(0) = 0`, while the circle has `H = -F(0) = (-1, 0)` (these two
examples are computed by hand, not proved here).
-/

namespace RicciFlow.MeanCurvatureFlow.LabelChange

open RicciFlow.MeanCurvatureFlow.MeanCurvatureVector Module

section ChainRule

variable {D D' E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup D']
  [NormedSpace ℝ D'] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order chain rule. If `F` is `C²` at `φ x` and `φ` is `C²` at `x`, then
`D²(F ∘ φ)(x)(u, v) = D²F(φ x)(dφ_x u, dφ_x v) + dF_{φ x}(D²φ(x)(u, v))`, where `D²G(x)(u, v)`
is `fderiv ℝ (fderiv ℝ G) x u v`: differentiate `y ↦ dG_y` in the direction `u`, then apply the
result to `v`. The `C²` hypotheses give the first chain rule `d(F ∘ φ)_y = dF_{φ y} ∘ dφ_y` for
all `y` near `x` and the differentiability of `dF` at `φ x` and of `dφ` at `x`. -/
theorem fderiv_fderiv_comp {F : D → E} {φ : D' → D} {x : D'} (hF : ContDiffAt ℝ 2 F (φ x))
    (hφ : ContDiffAt ℝ 2 φ x) (u v : D') :
    fderiv ℝ (fderiv ℝ (F ∘ φ)) x u v =
      fderiv ℝ (fderiv ℝ F) (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v) +
        fderiv ℝ F (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) := by
  have h1F : ∀ᶠ y in nhds x, ContDiffAt ℝ 1 F (φ y) :=
    hφ.continuousAt.eventually ((hF.of_le (by norm_num)).eventually (by simp))
  have h1φ : ∀ᶠ y in nhds x, ContDiffAt ℝ 1 φ y := (hφ.of_le (by norm_num)).eventually (by simp)
  have heq : fderiv ℝ (F ∘ φ) =ᶠ[nhds x] fun y => (fderiv ℝ F (φ y)).comp (fderiv ℝ φ y) := by
    filter_upwards [h1F, h1φ] with y hy hy'
    exact fderiv_comp y (hy.differentiableAt one_ne_zero) (hy'.differentiableAt one_ne_zero)
  have hdF : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (φ x)) (φ x) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hdφ : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hc : HasFDerivAt (fun y => fderiv ℝ F (φ y))
      ((fderiv ℝ (fderiv ℝ F) (φ x)).comp (fderiv ℝ φ x)) x :=
    hdF.comp x ((hφ.differentiableAt (by norm_num)).hasFDerivAt)
  rw [heq.fderiv_eq, (hc.clm_comp hdφ).fderiv]
  simp [add_comm]

end ChainRule

variable {D D' E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [NormedSpace ℝ D'] [FiniteDimensional ℝ D']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] in
/-- Relabelling by a map with onto differential does not change the tangent space:
`range d(F ∘ φ)_x = range dF_{φ x}` when `F` is differentiable at `φ x`, `φ` is differentiable at
`x` and `dφ_x` is onto. The chain rule writes `d(F ∘ φ)_x = dF_{φ x} ∘ dφ_x`; surjectivity of
`dφ_x` gives the reverse inclusion. -/
theorem tangentSpace_comp {F : D → E} {φ : D' → D} {x : D'} (hF : DifferentiableAt ℝ F (φ x))
    (hφ : DifferentiableAt ℝ φ x) (hsurj : Function.Surjective (fderiv ℝ φ x)) :
    tangentSpace (F ∘ φ) x = tangentSpace F (φ x) := by
  ext w
  simp only [tangentSpace, LinearMap.mem_range, ContinuousLinearMap.coe_coe, fderiv_comp x hF hφ,
    ContinuousLinearMap.coe_comp, Function.comp_apply]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨fderiv ℝ φ x y, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hsurj y
    exact ⟨z, rfl⟩

/-- The second fundamental form is unchanged by a change of labels:
`A_{F ∘ φ}(x)(u, v) = A_F(φ x)(dφ_x u, dφ_x v)`. The `C²` hypotheses give the second-order chain
rule `fderiv_fderiv_comp`; its extra term `dF_{φ x}(D²φ(x)(u, v))` is tangent to `F` at `φ x`.
Surjectivity of `dφ_x` makes the tangent spaces of `F ∘ φ` at `x` and of `F` at `φ x` equal, so
both sides are normal parts for the same projection, which removes the tangent term. -/
theorem secondFundamentalForm_comp {F : D → E} {φ : D' → D} {x : D'}
    (hF : ContDiffAt ℝ 2 F (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (hsurj : Function.Surjective (fderiv ℝ φ x)) (u v : D') :
    secondFundamentalForm (F ∘ φ) x u v =
      secondFundamentalForm F (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v) := by
  have hT := tangentSpace_comp (hF.differentiableAt (by norm_num))
    (hφ.differentiableAt (by norm_num)) hsurj
  have ht : fderiv ℝ F (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) ∈ tangentSpace F (φ x) :=
    ⟨_, rfl⟩
  simp only [secondFundamentalForm, normalPart, fderiv_fderiv_comp hF hφ u v]
  rw [starProjection_congr hT, map_add, Submodule.starProjection_eq_self_iff.mpr ht]
  abel

/-- The mean curvature vector does not depend on the labels: `H_{F ∘ φ}(x) = H_F(φ x)`, computed
in any bases `b'` of `D'` and `b` of `D` indexed by the same finite type. The `C²` hypotheses and
surjectivity of `dφ_x` give `A_{F ∘ φ}(x)(u, v) = A_F(φ x)(dφ_x u, dφ_x v)`. Bijectivity of
`dφ_x` makes `dφ_x b'` a basis of `D`, in which the Gram matrix of `F` equals the Gram matrix of
`F ∘ φ` in `b'`; then basis independence passes from `dφ_x b'` to `b`. -/
theorem meanCurvatureVector_comp {ι : Type*} [Fintype ι] [DecidableEq ι] {F : D → E}
    {φ : D' → D} {x : D'} (hF : ContDiffAt ℝ 2 F (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (hbij : Function.Bijective (fderiv ℝ φ x)) (b' : Basis ι ℝ D') (b : Basis ι ℝ D) :
    meanCurvatureVector (F ∘ φ) x b' = meanCurvatureVector F (φ x) b := by
  let L : D' ≃ₗ[ℝ] D := LinearEquiv.ofBijective (fderiv ℝ φ x : D' →ₗ[ℝ] D) hbij
  have hd : fderiv ℝ (F ∘ φ) x = (fderiv ℝ F (φ x)).comp (fderiv ℝ φ x) :=
    fderiv_comp x (hF.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num))
  have hg : gram (F ∘ φ) x b' = gram F (φ x) (b'.map L) := by
    ext i j
    simp [gram, hd, L]
  calc meanCurvatureVector (F ∘ φ) x b'
      = meanCurvatureVector F (φ x) (b'.map L) := by
        simp [meanCurvatureVector, hg, secondFundamentalForm_comp hF hφ hbij.2, L]
    _ = meanCurvatureVector F (φ x) b := meanCurvatureVector_basis_indep F (φ x) _ b

end RicciFlow.MeanCurvatureFlow.LabelChange
