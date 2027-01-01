/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.MeanCurvatureVector
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # The Laplace–Beltrami operator of the position map is the mean curvature vector

Source: Differential Geometry Stacks Project, Mean Curvature Flow, heat-balls/coordinates
(#normal, the Koszul formula) and index (#coordinate-law).

Let `F : D → E` map a finite-dimensional real normed space `D` (coordinates) into a real inner
product space `E`, let `x ∈ D`, and fix a basis `b` of `D`. Write `∂ᵢ` for the derivative in
direction `bᵢ`, `∂ᵢⱼF = D²F(x)(bᵢ, bⱼ)` and `gᵢⱼ(y) = ⟨dF_y bᵢ, dF_y bⱼ⟩` (the induced metric).
Assume `F` is `C²` at `x`. Everything is pointwise at `x`; no chart change is used.

* **Koszul formula** (`two_inner_hessian_eq_koszul`):
  `2⟨∂ᵢⱼF, ∂ₖF⟩ = ∂ᵢgⱼₖ + ∂ⱼgᵢₖ − ∂ₖgᵢⱼ`. Product rule plus symmetry of `D²F`.
* **Christoffel symbols** `Γᵢⱼˡ = Σₖ (g⁻¹)ˡᵏ · ½(∂ᵢgⱼₖ + ∂ⱼgᵢₖ − ∂ₖgᵢⱼ)`. If `dF_x` is injective,
  the tangential part of `∂ᵢⱼF` is `Σₗ Γᵢⱼˡ ∂ₗF` (`tangentialPart_hessian_eq_christoffel`).
* **Laplace–Beltrami operator** of `u : D → E`, componentwise and in coordinates:
  `Δ_g u = Σᵢⱼ (g⁻¹)ⁱʲ (∂ᵢⱼu − Σₗ Γᵢⱼˡ ∂ₗu)`. Then `Δ_g F = H`, the mean curvature vector
  `H = Σᵢⱼ (g⁻¹)ⁱʲ A(bᵢ, bⱼ)` of `MeanCurvatureVector` (trace, no factor `1/m`)
  (`laplaceBeltrami_self_eq_meanCurvatureVector`).

For the unit circle `θ ↦ (cos θ, sin θ)`: `g = 1`, `Γ = 0`, and `Δ_g F = F'' = −F = H`.

When `dF_x` is not injective, `g` is singular and Mathlib's `g⁻¹` is `0`; then `Δ_g F = 0 = H`,
so the last identity needs no injectivity hypothesis. Only the injective case has geometric
content.
-/

namespace RicciFlow.MeanCurvatureFlow.LaplaceBeltramiPosition

open Module RicciFlow.MeanCurvatureFlow.MeanCurvatureVector

/-- **Koszul formula in coordinates.** For `F` `C²` at `x` and a basis `b` of the domain,
`2⟨∂ᵢⱼF, ∂ₖF⟩ = ∂ᵢgⱼₖ + ∂ⱼgᵢₖ − ∂ₖgᵢⱼ` at `x`, where `gₚq(y) = ⟨dF_y bₚ, dF_y b_q⟩` and `∂ᵢ`
differentiates in direction `bᵢ`. The `C²` hypothesis makes `dF` differentiable at `x`
(product rule `∂ᵢgₚq = ⟨∂ᵢₚF, ∂_qF⟩ + ⟨∂ₚF, ∂ᵢ_qF⟩`) and `D²F(x)` symmetric, which cancels
four of the six terms. No finite-dimensionality is needed: the product rule only involves the
three fixed vectors `bᵢ, bⱼ, bₖ`. (The frozen target of #214 carried `[FiniteDimensional ℝ D]`;
it is kept as a typed test in the checks, derived from this more general lemma.) -/
theorem two_inner_hessian_eq_koszul {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    {F : D → E} {x : D}
    (hF : ContDiffAt ℝ 2 F x) (b : Basis ι ℝ D) (i j k : ι) :
    2 * @inner ℝ E _ (fderiv ℝ (fderiv ℝ F) x (b i) (b j)) (fderiv ℝ F x (b k)) =
      fderiv ℝ (fun y => gram F y b j k) x (b i) + fderiv ℝ (fun y => gram F y b i k) x (b j) -
        fderiv ℝ (fun y => gram F y b i j) x (b k) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsym : ∀ u v, fderiv ℝ (fderiv ℝ F) x u v = fderiv ℝ (fderiv ℝ F) x v u :=
    hF.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hg : ∀ p q : ι, ∀ v : D, fderiv ℝ (fun y => gram F y b p q) x v =
      @inner ℝ E _ (fderiv ℝ (fderiv ℝ F) x v (b p)) (fderiv ℝ F x (b q)) +
        @inner ℝ E _ (fderiv ℝ F x (b p)) (fderiv ℝ (fderiv ℝ F) x v (b q)) := by
    intro p q v
    have hdi : ∀ r : ι, DifferentiableAt ℝ (fun y => fderiv ℝ F y (b r)) x :=
      fun r => hd.clm_apply (differentiableAt_const _)
    have hdi' : ∀ r : ι, fderiv ℝ (fun y => fderiv ℝ F y (b r)) x v =
        fderiv ℝ (fderiv ℝ F) x v (b r) := by
      intro r
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    change fderiv ℝ (fun y => @inner ℝ E _ (fderiv ℝ F y (b p)) (fderiv ℝ F y (b q))) x v = _
    rw [fderiv_inner_apply (𝕜 := ℝ) (hdi p) (hdi q), hdi', hdi', add_comm]
  rw [hg, hg, hg, hsym (b j) (b i), hsym (b k) (b i), hsym (b k) (b j),
    real_inner_comm (fderiv ℝ (fderiv ℝ F) x (b i) (b k)) (fderiv ℝ F x (b j))]
  ring

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coordinate derivative `∂ₖgᵢⱼ(x)`: the derivative at `x`, in direction `bₖ`, of the
induced metric coefficient `y ↦ gᵢⱼ(y) = ⟨dF_y bᵢ, dF_y bⱼ⟩`. -/
noncomputable def metricDeriv {ι : Type*} (F : D → E) (x : D) (b : Basis ι ℝ D)
    (k i j : ι) : ℝ :=
  fderiv ℝ (fun y => gram F y b i j) x (b k)

/-- The Christoffel symbol `Γᵢⱼˡ = Σₖ (g⁻¹)ˡᵏ · ½(∂ᵢgⱼₖ + ∂ⱼgᵢₖ − ∂ₖgᵢⱼ)` of the induced
metric at `x`, in the basis `b`. (`g⁻¹` is Mathlib's inverse, `0` if `g` is singular.) -/
noncomputable def christoffel {ι : Type*} [Fintype ι] [DecidableEq ι] (F : D → E) (x : D)
    (b : Basis ι ℝ D) (i j l : ι) : ℝ :=
  ∑ k, (gram F x b)⁻¹ l k *
    ((metricDeriv F x b i j k + metricDeriv F x b j i k - metricDeriv F x b k i j) / 2)

/-- The Laplace–Beltrami operator of the induced metric of `F`, applied to `u : D → E`
componentwise, in coordinates: `Δ_g u(x) = Σᵢⱼ (g⁻¹)ⁱʲ (∂ᵢⱼu − Σₗ Γᵢⱼˡ ∂ₗu)`, with
`∂ᵢⱼu = D²u(x)(bᵢ, bⱼ)`. Sign: on a line it is `u''` (the analyst's sign, `≤ 0` at a max). -/
noncomputable def laplaceBeltrami {ι : Type*} [Fintype ι] [DecidableEq ι] (F u : D → E)
    (x : D) (b : Basis ι ℝ D) : E :=
  ∑ i, ∑ j, (gram F x b)⁻¹ i j •
    (fderiv ℝ (fderiv ℝ u) x (b i) (b j) - ∑ l, christoffel F x b i j l • fderiv ℝ u x (b l))

/-- The tangential part of `∂ᵢⱼF` is `Σₗ Γᵢⱼˡ ∂ₗF`, assuming `F` is `C²` at `x` (used for
the Koszul formula) and the vectors `∂ₖF = dF_x bₖ` are linearly independent (so `g` is
invertible). Proof: `v = Σₗ Γᵢⱼˡ ∂ₗF` lies in `T`; by Koszul `Γᵢⱼˡ = Σₖ (g⁻¹)ˡᵏ⟨∂ᵢⱼF, ∂ₖF⟩`, so
`⟨v, ∂ₖF⟩ = (g g⁻¹ c)ₖ = ⟨∂ᵢⱼF, ∂ₖF⟩`; hence `∂ᵢⱼF − v ⊥ T` and `v` is the projection. -/
theorem tangentialPart_hessian_eq_christoffel_of_linearIndependent {ι : Type*} [Fintype ι]
    [DecidableEq ι] {F : D → E} {x : D} (hF : ContDiffAt ℝ 2 F x) (b : Basis ι ℝ D)
    (hli : LinearIndependent ℝ (fun k => fderiv ℝ F x (b k))) (i j : ι) :
    (tangentSpace F x).starProjection (fderiv ℝ (fderiv ℝ F) x (b i) (b j)) =
      ∑ l, christoffel F x b i j l • fderiv ℝ F x (b l) := by
  set G := gram F x b with hGdef
  set w := fderiv ℝ (fderiv ℝ F) x (b i) (b j) with hw
  set c' : ι → ℝ := fun k => @inner ℝ E _ w (fderiv ℝ F x (b k)) with hc'
  have hGg : Matrix.gram ℝ (fun k => fderiv ℝ F x (b k)) = G := by
    ext p q
    simp [Matrix.gram_apply, G, gram]
  have hGu : IsUnit G.det := by
    rw [← hGg]
    exact (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli).isUnit
  have hc : ∀ l, christoffel F x b i j l = (Matrix.mulVec G⁻¹ c') l := by
    intro l
    simp only [christoffel, metricDeriv, Matrix.mulVec, dotProduct, G]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← two_inner_hessian_eq_koszul hF b i j k]
    simp [c', w]
  have hGs : ∀ p q, G p q = G q p := fun p q => by
    simp only [G, gram]
    exact real_inner_comm _ _
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ⟨b l, rfl⟩
  · rintro z ⟨y, rfl⟩
    rw [← b.sum_repr y]
    simp only [ContinuousLinearMap.coe_coe, map_sum, map_smul, inner_sum, inner_smul_right]
    refine Finset.sum_eq_zero fun k _ => ?_
    suffices h : @inner ℝ E _ (∑ l, christoffel F x b i j l • fderiv ℝ F x (b l))
        (fderiv ℝ F x (b k)) = c' k by
      rw [inner_sub_left, h]
      simp [c']
    calc @inner ℝ E _ (∑ l, christoffel F x b i j l • fderiv ℝ F x (b l)) (fderiv ℝ F x (b k))
        = ∑ l, G k l * (Matrix.mulVec G⁻¹ c') l := by
          simp only [sum_inner, real_inner_smul_left, hc]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hGs k l]
          simp only [G, gram]
          ring
      _ = (Matrix.mulVec G (Matrix.mulVec G⁻¹ c')) k := by simp [Matrix.mulVec, dotProduct]
      _ = c' k := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mulVec]

/-- **Gauss formula, tangential part.** If `F` is `C²` at `x` and `dF_x` is injective, the
orthogonal projection of `∂ᵢⱼF` onto `T = range dF_x` is `Σₗ Γᵢⱼˡ ∂ₗF`. Injectivity makes the
`∂ₖF` linearly independent. It is needed: for `F(y₁, y₂) = y₁ + y₂²/2 : ℝ² → ℝ`, `g` is
singular so `Γ = 0`, while `∂₂₂F = 1` is tangent. -/
theorem tangentialPart_hessian_eq_christoffel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : D → E} {x : D} (hF : ContDiffAt ℝ 2 F x) (hinj : Function.Injective (fderiv ℝ F x))
    (b : Basis ι ℝ D) (i j : ι) :
    (tangentSpace F x).starProjection (fderiv ℝ (fderiv ℝ F) x (b i) (b j)) =
      ∑ l, christoffel F x b i j l • fderiv ℝ F x (b l) := by
  exact tangentialPart_hessian_eq_christoffel_of_linearIndependent hF b
    ((b.linearIndependent.map' (fderiv ℝ F x : D →ₗ[ℝ] E)
      (LinearMap.ker_eq_bot.mpr hinj))) i j

/-- **`Δ_g F = H`.** For `F` `C²` at `x`, the Laplace–Beltrami operator of the induced metric
applied to the position `F` is the mean curvature vector: `∂ᵢⱼF − Γᵢⱼˡ∂ₗF` is the normal part
`A(bᵢ, bⱼ)` of `∂ᵢⱼF` (previous theorem), and tracing with `g⁻¹` gives `H`. If `g` is singular,
both sides are `0` because Mathlib's `g⁻¹` is `0`, so no injectivity hypothesis is needed. -/
theorem laplaceBeltrami_self_eq_meanCurvatureVector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : D → E} {x : D} (hF : ContDiffAt ℝ 2 F x) (b : Basis ι ℝ D) :
    laplaceBeltrami F F x b = meanCurvatureVector F x b := by
  by_cases hG : IsUnit (gram F x b).det
  · have hli : LinearIndependent ℝ (fun k => fderiv ℝ F x (b k)) := by
      apply Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ)
      have : Matrix.gram ℝ (fun k => fderiv ℝ F x (b k)) = gram F x b := by
        ext p q
        simp [Matrix.gram_apply, gram]
      rw [this]
      exact hG.ne_zero
    simp only [laplaceBeltrami, meanCurvatureVector, secondFundamentalForm, normalPart,
      ← tangentialPart_hessian_eq_christoffel_of_linearIndependent hF b hli]
  · simp [laplaceBeltrami, meanCurvatureVector, Matrix.nonsing_inv_apply_not_isUnit _ hG]

end RicciFlow.MeanCurvatureFlow.LaplaceBeltramiPosition
