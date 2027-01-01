/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Normal projection of vertical vectors for a graph

Source: *The second fundamental form of a graph*, Mean Curvature Flow, Smooth flows,
ricciflow.org/threetheorems/mean-curvature-flow/curvature/graph.html, section
"How long is a projected vertical vector?".

This file proves the linear-algebra half of that page. Let `D` (horizontal) and `V`
(vertical) be finite-dimensional real inner product spaces and put the Euclidean
(`L²`) product norm on `E = D ⊕ V`, that is `WithLp 2 (D × V)`. A graph `z ↦ (z, u z)` has,
at a point with slope `B = Du : D → V`, the tangent space
`T = {(p, B p) : p ∈ D}`. Write `Bᵀ` for the adjoint of `B` and `q = (I + B Bᵀ)⁻¹`.

* `I + B Bᵀ` is invertible, because `⟨(I + B Bᵀ) w, w⟩ = |w|² + |Bᵀ w|²`.
* The orthogonal projection `Π` onto the normal space `Tᗮ` sends a vertical vector to
  `Π (0, v) = (-Bᵀ q v, q v)`.
* For vertical vectors, `⟨Π (0, v), Π (0, w)⟩ = ⟨v, q w⟩`; only one factor of `q` appears.
* At a point of zero slope, `B = 0`, the projection fixes vertical vectors:
  `Π (0, v) = (0, v)`. With `v = u_{ij}` this is `A(∂ᵢ, ∂ⱼ) = (0, u_{ij})` at the center.

The identification `A(∂ᵢ, ∂ⱼ) = Π (0, u_{ij})` itself, and the evolution equations, are the
calculus half of the page and are not formalized here.
-/

namespace RicciFlow.MeanCurvatureFlow.GraphSecondFundamentalForm

variable {D V : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The operator `I + B Bᵀ` on the vertical space is invertible. Here `Bᵀ` is the adjoint
`ContinuousLinearMap.adjoint B`. The proof uses `⟨(I + B Bᵀ) w, w⟩ = |w|² + |Bᵀ w|²`, so the
kernel is zero, and finite dimensionality of `V` turns injectivity into invertibility. -/
theorem isUnit_one_add_comp_adjoint (B : D →L[ℝ] V) :
    IsUnit (1 + B ∘L ContinuousLinearMap.adjoint B) := by
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.ker_eq_bot']
  intro w hw
  have h0 : (1 + B ∘L ContinuousLinearMap.adjoint B) w = 0 := hw
  have h1 : inner ℝ ((1 + B ∘L ContinuousLinearMap.adjoint B) w) w =
      ‖w‖ ^ 2 + ‖ContinuousLinearMap.adjoint B w‖ ^ 2 := by
    simp only [add_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, inner_add_left, real_inner_self_eq_norm_sq]
    rw [← ContinuousLinearMap.adjoint_inner_right B (ContinuousLinearMap.adjoint B w) w,
      real_inner_self_eq_norm_sq]
  rw [h0, inner_zero_left] at h1
  have h2 : ‖w‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖ContinuousLinearMap.adjoint B w‖]
  simpa using h2

/-- The vector `w = q v`, with `q = (I + B Bᵀ)⁻¹`, solves `w + B Bᵀ w = v`. This uses the
invertibility of `I + B Bᵀ` from `isUnit_one_add_comp_adjoint`. -/
theorem inverse_apply_add (B : D →L[ℝ] V) (v : V) :
    Ring.inverse (1 + B ∘L ContinuousLinearMap.adjoint B) v +
      B (ContinuousLinearMap.adjoint B
        (Ring.inverse (1 + B ∘L ContinuousLinearMap.adjoint B) v)) = v := by
  have h := congrArg (fun T : V →L[ℝ] V => T v)
    (Ring.mul_inverse_cancel _ (isUnit_one_add_comp_adjoint B))
  simpa only [mul_apply_eq_comp, add_apply,
    one_apply_eq_self, ContinuousLinearMap.comp_apply] using h

/-- Normal projection of a vertical vector, with the normal coefficient given implicitly.
If `w + B Bᵀ w = v`, then the orthogonal projection of `(0, v)` onto the normal space of the
graph tangent space `T = {(p, B p)}` is `N(w) = (-Bᵀ w, w)`. The vector `N(w)` is normal since
`⟨(p, B p), (-Bᵀ w, w)⟩ = -⟨B p, w⟩ + ⟨B p, w⟩ = 0`, and the error
`(0, v) - N(w) = (Bᵀ w, B Bᵀ w)` is tangent by the hypothesis on `w`. -/
theorem normalProjection_vertical_of_add (B : D →L[ℝ] V) (v w : V)
    (hw : w + B (ContinuousLinearMap.adjoint B w) = v) :
    ((LinearMap.graph (B : D →ₗ[ℝ] V)).comap
        (WithLp.linearEquiv 2 ℝ (D × V)).toLinearMap)ᗮ.starProjection
        (WithLp.toLp 2 ((0 : D), v)) =
      WithLp.toLp 2 (-(ContinuousLinearMap.adjoint B w), w) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [Submodule.mem_orthogonal]
    intro x hx
    have hx' : (WithLp.ofLp x).2 = B (WithLp.ofLp x).1 := hx
    rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_neg_right, hx',
      ContinuousLinearMap.adjoint_inner_right]
    ring
  · intro y hy
    refine Submodule.inner_right_of_mem_orthogonal ?_ hy
    change (WithLp.ofLp (WithLp.toLp 2 ((0 : D), v) -
        WithLp.toLp 2 (-(ContinuousLinearMap.adjoint B w), w))).2 =
      B (WithLp.ofLp (WithLp.toLp 2 ((0 : D), v) -
        WithLp.toLp 2 (-(ContinuousLinearMap.adjoint B w), w))).1
    simp [← hw]

/-- **Normal projection of a vertical vector.** For the graph tangent space
`T = {(p, B p) : p ∈ D}` in `D ⊕₂ V`, the orthogonal projection onto the normal space `Tᗮ` is
`Π (0, v) = (-Bᵀ q v, q v)` with `q = (I + B Bᵀ)⁻¹` (written `Ring.inverse`; it is a genuine
inverse by `isUnit_one_add_comp_adjoint`). -/
theorem normalProjection_vertical (B : D →L[ℝ] V) (v : V) :
    ((LinearMap.graph (B : D →ₗ[ℝ] V)).comap
        (WithLp.linearEquiv 2 ℝ (D × V)).toLinearMap)ᗮ.starProjection
        (WithLp.toLp 2 ((0 : D), v)) =
      WithLp.toLp 2
        (-(ContinuousLinearMap.adjoint B
            (Ring.inverse (1 + B ∘L ContinuousLinearMap.adjoint B) v)),
          Ring.inverse (1 + B ∘L ContinuousLinearMap.adjoint B) v) :=
  normalProjection_vertical_of_add B v _ (inverse_apply_add B v)

/-- **Inner products of projected vertical vectors.** With `Π` the normal projection of the
graph and `q = (I + B Bᵀ)⁻¹`, `⟨Π (0, v), Π (0, w)⟩ = ⟨v, q w⟩`. The calculation is
`⟨Bᵀ q v, Bᵀ q w⟩ + ⟨q v, q w⟩ = ⟨(I + B Bᵀ) q v, q w⟩ = ⟨v, q w⟩`, using the explicit
projection formula and `(I + B Bᵀ) q = I`. -/
theorem inner_normalProjection_vertical (B : D →L[ℝ] V) (v w : V) :
    inner ℝ
        (((LinearMap.graph (B : D →ₗ[ℝ] V)).comap
          (WithLp.linearEquiv 2 ℝ (D × V)).toLinearMap)ᗮ.starProjection
          (WithLp.toLp 2 ((0 : D), v)))
        (((LinearMap.graph (B : D →ₗ[ℝ] V)).comap
          (WithLp.linearEquiv 2 ℝ (D × V)).toLinearMap)ᗮ.starProjection
          (WithLp.toLp 2 ((0 : D), w))) =
      inner ℝ v (Ring.inverse (1 + B ∘L ContinuousLinearMap.adjoint B) w) := by
  rw [normalProjection_vertical, normalProjection_vertical]
  have e : inner ℝ v (Ring.inverse (1 + B ∘L ContinuousLinearMap.adjoint B) w) =
      inner ℝ (Ring.inverse (1 + B ∘L ContinuousLinearMap.adjoint B) v +
        B (ContinuousLinearMap.adjoint B
          (Ring.inverse (1 + B ∘L ContinuousLinearMap.adjoint B) v)))
        (Ring.inverse (1 + B ∘L ContinuousLinearMap.adjoint B) w) := by
    rw [inverse_apply_add]
  rw [e, inner_add_left, ← ContinuousLinearMap.adjoint_inner_right B, WithLp.prod_inner_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, inner_neg_neg]
  ring

/-- **Zero slope.** At a point where the graph has zero slope, `B = 0`, the normal projection
fixes vertical vectors: `Π (0, v) = (0, v)`. This is the step `A(∂ᵢ, ∂ⱼ) = (0, u_{ij})` at the
center of the graph chart, where `Du = 0`. -/
theorem normalProjection_vertical_of_eq_zero (B : D →L[ℝ] V) (hB : B = 0) (v : V) :
    ((LinearMap.graph (B : D →ₗ[ℝ] V)).comap
        (WithLp.linearEquiv 2 ℝ (D × V)).toLinearMap)ᗮ.starProjection
        (WithLp.toLp 2 ((0 : D), v)) = WithLp.toLp 2 ((0 : D), v) := by
  rw [normalProjection_vertical_of_add B v v (by simp [hB])]
  simp [hB]

end RicciFlow.MeanCurvatureFlow.GraphSecondFundamentalForm
