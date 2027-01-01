/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.MeanCurvatureVector

/-! # The mean curvature vector under an isometric embedding of the ambient space

Source: Differential Geometry Stacks Project, Mean Curvature Flow, index (#trace, #flow-law).

Let `F : D → E` be a map from a finite-dimensional real normed space `D` into a real inner
product space `E`, and let `J : E → E'` be a *linear isometric embedding* into a
finite-dimensional real inner product space `E'`, so `⟨J v, J w⟩ = ⟨v, w⟩`. Then the mean
curvature vector `H = Σᵢⱼ (g⁻¹)ᵢⱼ A(bᵢ, bⱼ)` of `J ∘ F` is the image of that of `F`:
`H[J ∘ F](x) = J (H[F](x))`. So a submanifold of a flat subspace has the same mean curvature
vector whether it is viewed in the subspace or in the larger space; for instance a circle of
radius `a` in a plane of `ℝ³` has `H = -(1/a²)·(position)` in `ℝ³` as in the plane.

Proof. The chain rule gives `d(J ∘ F) = J ∘ dF` and `D²(J ∘ F) = J ∘ D²F`. Lean's `fderiv`
is totalized: it is `0` at a point where the map is not differentiable. Because `J` has a
continuous linear left inverse `π`, both identities hold at every point, without any
differentiability assumption. Apply the left-inverse argument first to `F`: if `F` is not
differentiable at `y`, neither is `J ∘ F` (else `F = π ∘ (J ∘ F)` would be), and both first
derivatives are `0`. Then apply it again to the map `y ↦ dF_y`, with postcomposition by `J` on
operator spaces and its left inverse, postcomposition by `π`. The two zero conventions apply
separately. Failure of differentiability of `F` at `x` forces `dF_x = 0`, but it does not by
itself force the derivative of `y ↦ dF_y` to vanish at `x`. For example, let `f(0) = 1` and
`f(t) = t²` for `t ≠ 0`. Then the totalized derivative is `2t` at every `t`, so its derivative
at `0` is `2`. Hence:

* the Gram matrix is unchanged, since `⟨J dF u, J dF v⟩ = ⟨dF u, dF v⟩`;
* the tangent space of `J ∘ F` is `J(T)`, where `T = range dF_x`;
* the orthogonal projection onto `J(T)` of `J w` is `J (P_T w)`, because `J (P_T w) ∈ J(T)` and
  `J w - J (P_T w) = J (w - P_T w)` is orthogonal to `J(T)` (`J` preserves inner products).
  So the normal part of `J w` is `J` of the normal part of `w`, and `A[J ∘ F] = J ∘ A[F]`.

Summing gives `H[J ∘ F] = J H[F]`. No injectivity of `dF_x` is used. The isometry hypothesis
is needed, and keeping the tangent projections is not enough. The homothety `S = 2 · id` maps
`T` to itself and keeps orthogonal projections, but it multiplies the Gram matrix by `4`. So
`H[S ∘ F] = H[F] / 2`, while `S (H[F]) = 2 H[F]` (see the contrast in the checks file).
-/

namespace RicciFlow.MeanCurvatureFlow.MeanCurvatureIsometric

open RicciFlow.MeanCurvatureFlow.MeanCurvatureVector

/-- If a continuous linear map `L : E → E'` has a continuous linear left inverse `π`, then
`d(L ∘ G)_y = L ∘ dG_y` at every point `y`. At a point where `G` is differentiable this is the
chain rule. At a point where `G` is not differentiable, `L ∘ G` is not differentiable either
(otherwise `G = π ∘ (L ∘ G)` would be), and both sides are `0`. -/
theorem fderiv_comp_of_leftInverse {D E E' : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (L : E →L[ℝ] E') (π : E' →L[ℝ] E) (hπ : ∀ v, π (L v) = v) (G : D → E) (y : D) :
    fderiv ℝ (L ∘ G) y = L.comp (fderiv ℝ G y) := by
  by_cases hG : DifferentiableAt ℝ G y
  · exact fderiv_comp y L.differentiableAt hG |>.trans (by rw [L.fderiv])
  · have hLG : ¬ DifferentiableAt ℝ (L ∘ G) y := by
      intro h
      apply hG
      have h2 := π.differentiableAt.comp y h
      have e : (π ∘ L ∘ G) = G := by
        funext z
        simp [hπ]
      rwa [e] at h2
    rw [fderiv_zero_of_not_differentiableAt hG, fderiv_zero_of_not_differentiableAt hLG]
    simp

variable {D E E' : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E']
  [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

/-- A linear isometric embedding `J : E → E'` into a finite-dimensional space has a continuous
linear left inverse: an algebraic left inverse is continuous because `E'` is finite-dimensional.
-/
theorem exists_leftInverse (J : E →ₗᵢ[ℝ] E') :
    ∃ π : E' →L[ℝ] E, ∀ v, π (J v) = v := by
  obtain ⟨π, hπ⟩ := (J.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr J.injective)
  refine ⟨LinearMap.toContinuousLinearMap π, fun v => ?_⟩
  simpa using LinearMap.congr_fun hπ v

omit [FiniteDimensional ℝ D] in
/-- The first derivative of `J ∘ F` is `J ∘ dF`, at every point. -/
theorem fderiv_comp_linearIsometry (J : E →ₗᵢ[ℝ] E') (F : D → E) (y : D) :
    fderiv ℝ (J ∘ F) y = J.toContinuousLinearMap.comp (fderiv ℝ F y) := by
  obtain ⟨π, hπ⟩ := exists_leftInverse J
  exact fderiv_comp_of_leftInverse J.toContinuousLinearMap π hπ F y

omit [FiniteDimensional ℝ D] in
/-- The second derivative of `J ∘ F` is `J` applied to the second derivative of `F`, at every
point. Apply `fderiv_comp_of_leftInverse` to the map `y ↦ dF_y`, with `L` postcomposition by
`J` and `P` postcomposition by a left inverse of `J`. This does not use that `D²F_x = 0` when
`F` is not differentiable at `x`, which can fail. -/
theorem fderiv_fderiv_comp_linearIsometry (J : E →ₗᵢ[ℝ] E') (F : D → E) (x u v : D) :
    fderiv ℝ (fderiv ℝ (J ∘ F)) x u v = J (fderiv ℝ (fderiv ℝ F) x u v) := by
  obtain ⟨π, hπ⟩ := exists_leftInverse J
  let L := ContinuousLinearMap.compL ℝ D E E' J.toContinuousLinearMap
  let P := ContinuousLinearMap.compL ℝ D E' E π
  have hP' : ∀ T, P (L T) = T := by
    intro T
    ext w
    simp [L, P, ContinuousLinearMap.compL_apply, hπ]
  have h1 : fderiv ℝ (J ∘ F) = L ∘ fderiv ℝ F := by
    funext y
    rw [fderiv_comp_linearIsometry]
    rfl
  rw [h1, fderiv_comp_of_leftInverse L P hP']
  rfl

omit [FiniteDimensional ℝ D] in
/-- The tangent space of `J ∘ F` at `x` is the image under `J` of the tangent space of `F`. -/
theorem tangentSpace_comp_linearIsometry (J : E →ₗᵢ[ℝ] E') (F : D → E) (x : D) :
    tangentSpace (J ∘ F) x = (tangentSpace F x).map J.toLinearMap := by
  rw [tangentSpace, tangentSpace, fderiv_comp_linearIsometry, ← LinearMap.range_comp]
  rfl

/-- The normal part of `J w` for `J ∘ F` is `J` of the normal part of `w` for `F`. -/
theorem normalPart_comp_linearIsometry (J : E →ₗᵢ[ℝ] E') (F : D → E) (x : D) (w : E) :
    normalPart (J ∘ F) x (J w) = J (normalPart F x w) := by
  rw [normalPart, normalPart, starProjection_congr (tangentSpace_comp_linearIsometry J F x),
    ← J.map_starProjection, map_sub]

omit [FiniteDimensional ℝ D] in
/-- The Gram matrix of `J ∘ F` equals that of `F`, since `J` preserves inner products. -/
theorem gram_comp_linearIsometry {ι : Type*} (J : E →ₗᵢ[ℝ] E') (F : D → E) (x : D)
    (b : Module.Basis ι ℝ D) : gram (J ∘ F) x b = gram F x b := by
  ext i j
  simp [gram, fderiv_comp_linearIsometry, J.inner_map_map]

/-- **Mean curvature under an isometric embedding.** For a linear isometric embedding
`J : E → E'` into a finite-dimensional inner product space, the mean curvature vector of
`J ∘ F` at `x` is `J` of the mean curvature vector of `F` at `x`, in any basis `b` of `D`.
No differentiability or injectivity hypothesis on `F` is needed: both sides are built from
`dF`, `D²F` and the normal projection, and each is carried over by `J`. -/
theorem meanCurvatureVector_comp_linearIsometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : E →ₗᵢ[ℝ] E') (F : D → E) (x : D) (b : Module.Basis ι ℝ D) :
    meanCurvatureVector (J ∘ F) x b = J (meanCurvatureVector F x b) := by
  simp only [meanCurvatureVector, secondFundamentalForm, gram_comp_linearIsometry,
    fderiv_fderiv_comp_linearIsometry, normalPart_comp_linearIsometry, map_sum, map_smul]

end RicciFlow.MeanCurvatureFlow.MeanCurvatureIsometric
