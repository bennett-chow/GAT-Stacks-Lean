/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.GraphSFFCalculus
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # The mean curvature of a hypersurface graph

Source: *The second fundamental form of a graph*, Mean Curvature Flow, Smooth flows,
ricciflow.org/threetheorems/mean-curvature-flow/curvature/graph.html, section "Result".

Let `D` be a finite-dimensional real inner product space and `u : D → ℝ` a function that is
`C²` near `z`. Its graph `X(y) = (y, u y)` is a hypersurface in `E = D ⊕ ℝ`, which carries the
Euclidean product norm (`WithLp 2 (D × ℝ)`). Write `∇u = ∇u(z)` for the gradient,
`uᵢ = Du(z) bᵢ` and `uᵢⱼ = D²u(z)(bᵢ, bⱼ)` in an orthonormal basis `b` of `D`, and
`W = √(1 + |∇u|²)`. The upward unit normal is `ν = (-∇u, 1) / W`.

We use the extrinsic definitions: the second fundamental form `A(v, w)` is the normal part of
`D²X(z)(v, w)`, the induced metric is the Gram matrix `gᵢⱼ = ⟨DX(z) bᵢ, DX(z) bⱼ⟩`, and the
mean curvature vector is the trace `H = Σᵢⱼ gⁱʲ A(bᵢ, bⱼ)`, with `gⁱʲ` the inverse matrix.
With this normalization the sphere of radius `r` has `|H| = n / r`, and `H` points into the
concave side. The theorem `meanCurvatureVector_graph` proves:

* `A(v, w) = (D²u(z)(v, w) / W) ν`;
* `gᵢⱼ = δᵢⱼ + uᵢ uⱼ`;
* `gⁱʲ = δᵢⱼ - uᵢ uⱼ / W²` (the Sherman–Morrison formula, using `Σₖ uₖ² = |∇u|² = W² - 1`);
* `H = (Σᵢⱼ gⁱʲ uᵢⱼ / W) ν`.

Away from critical points of `u` the scalar mean curvature `⟨H, ν⟩ = gⁱʲ uᵢⱼ / W` is not the
flat Laplacian: for `u(x) = x² / 2` on `ℝ` at `x = 1` it is `u'' / W³ = 2^{-3/2}`, not `1`.
At a critical point it reduces to `Δu(z)`, as in
`GraphSFFCalculus.secondFundamentalForm_graph_center`.
-/

namespace RicciFlow.MeanCurvatureFlow.GraphMeanCurvature

open RicciFlow.MeanCurvatureFlow.GraphSecondFundamentalForm
open RicciFlow.MeanCurvatureFlow.GraphSFFCalculus

section Definitions

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **induced metric** of a map `X : D → E` at `z` in an orthonormal basis `b` of `D`: the
Gram matrix `gᵢⱼ = ⟨DX(z) bᵢ, DX(z) bⱼ⟩` of the pulled-back Euclidean inner product. It is
positive definite exactly when `DX(z)` is injective, that is, when `X` is an immersion at `z`. -/
noncomputable def inducedMetric {ι : Type*} (X : D → E) (z : D) (b : ι → D) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => inner ℝ (fderiv ℝ X z (b i)) (fderiv ℝ X z (b j))

/-- The **second fundamental form** of a map `X : D → E` at `z`, extrinsic form:
`A(v, w) = Π (D²X(z)(v, w))`, where `Π` is the orthogonal projection of `E` onto the normal
space `(range DX(z))ᗮ`. No sign convention enters: `A` is vector-valued. -/
noncomputable def secondFundamentalForm (X : D → E) (z : D) (v w : D) : E :=
  (LinearMap.range (fderiv ℝ X z).toLinearMap)ᗮ.starProjection (fderiv ℝ (fderiv ℝ X) z v w)

/-- The **mean curvature vector** of `X : D → E` at `z`, computed in an orthonormal basis `b`
of `D`: the trace `H = Σᵢⱼ gⁱʲ A(bᵢ, bⱼ)` of the second fundamental form with respect to the
induced metric, `gⁱʲ` being the inverse of `inducedMetric X z b`. It is a trace, not an
average: the round sphere of radius `r` in `ℝⁿ⁺¹` has `|H| = n / r`. The value is meaningful
when `X` is an immersion at `z`; otherwise the matrix inverse is the junk value `0`. -/
noncomputable def meanCurvatureVector {ι : Type*} [Fintype ι] [DecidableEq ι] (X : D → E)
    (z : D) (b : ι → D) : E :=
  ∑ i, ∑ j, (inducedMetric X z b)⁻¹ i j • secondFundamentalForm X z (b i) (b j)

end Definitions

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]

/-- For `u : D → ℝ`, the adjoint of `Du(z) : D → ℝ` is multiplication by the gradient:
`Du(z)ᵀ c = c ∇u(z)`. Both sides have inner product `c Du(z) x` with every `x`. -/
theorem adjoint_fderiv_apply (u : D → ℝ) (z : D) (c : ℝ) :
    ContinuousLinearMap.adjoint (fderiv ℝ u z) c = c • gradient u z := by
  refine ext_inner_left ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right, inner_gradient_right,
    Real.inner_apply]
  simp [mul_comm]

/-- The derivative of `u` in the direction of its own gradient is `|∇u|²`. -/
theorem fderiv_gradient (u : D → ℝ) (z : D) :
    fderiv ℝ u z (gradient u z) = ‖gradient u z‖ ^ 2 := by
  rw [← inner_gradient_left, real_inner_self_eq_norm_sq]

/-- For a scalar graph, `q = (I + B Bᵀ)⁻¹` with `B = Du(z)` is division by
`W² = 1 + |∇u|²`, since `B Bᵀ c = c |∇u|²`. This uses the identity `w + B Bᵀ w = v` for
`w = q v` (`GraphSecondFundamentalForm.inverse_apply_add`). -/
theorem inverse_graph_apply (u : D → ℝ) (z : D) (v : ℝ) :
    Ring.inverse (1 + fderiv ℝ u z ∘L ContinuousLinearMap.adjoint (fderiv ℝ u z)) v =
      v / (1 + ‖gradient u z‖ ^ 2) := by
  have h := inverse_apply_add (fderiv ℝ u z) v
  set w := Ring.inverse (1 + fderiv ℝ u z ∘L ContinuousLinearMap.adjoint (fderiv ℝ u z)) v
  rw [adjoint_fderiv_apply, map_smul, fderiv_gradient, smul_eq_mul] at h
  rw [eq_div_iff (by positivity)]
  linear_combination h

/-- Parseval for the gradient: `Σₖ uₖ² = |∇u|²` with `uₖ = Du(z) bₖ`, `b` orthonormal. -/
theorem sum_fderiv_mul_self {ι : Type*} [Fintype ι] (u : D → ℝ) (z : D)
    (b : OrthonormalBasis ι ℝ D) :
    ∑ k, fderiv ℝ u z (b k) * fderiv ℝ u z (b k) = ‖gradient u z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
  simp [inner_gradient_left, inner_gradient_right]

/-- **Mean curvature of a hypersurface graph.** Let `u : D → ℝ` be `C²` at `z`, let `b` be an
orthonormal basis of `D`, write `X(y) = (y, u y)` in `D ⊕₂ ℝ`, `uᵢ = Du(z) bᵢ`,
`uᵢⱼ = D²u(z)(bᵢ, bⱼ)`, `W = √(1 + |∇u(z)|²)` and `ν = W⁻¹ (-∇u(z), 1)` (the upward unit
normal). Then
1. `A(v, w) = (D²u(z)(v, w) / W) ν`;
2. the induced metric is `gᵢⱼ = δᵢⱼ + uᵢ uⱼ`;
3. its inverse is `gⁱʲ = δᵢⱼ - uᵢ uⱼ / W²`;
4. the mean curvature vector is `H = Σᵢⱼ gⁱʲ A(bᵢ, bⱼ) = (Σᵢⱼ gⁱʲ uᵢⱼ / W) ν`.
Part 1 specializes `GraphSFFCalculus.secondFundamentalForm_graph` to `V = ℝ`, where
`Du(z)ᵀ c = c ∇u` and `(I + B Bᵀ)⁻¹` is division by `W²`. Part 3 is the Sherman–Morrison
formula; the check `g g⁻¹ = I` uses `Σₖ uₖ² = |∇u|²`. The `C²` hypothesis is used for the
second derivative of `X` and for differentiability of `u` at `z`. -/
theorem meanCurvatureVector_graph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : D → ℝ) (z : D) (hu : ContDiffAt ℝ 2 u z) (b : OrthonormalBasis ι ℝ D) :
    (∀ v w : D,
      secondFundamentalForm (fun y => WithLp.toLp 2 (y, u y)) z v w =
        (fderiv ℝ (fderiv ℝ u) z v w / Real.sqrt (1 + ‖gradient u z‖ ^ 2)) •
          ((Real.sqrt (1 + ‖gradient u z‖ ^ 2))⁻¹ •
            WithLp.toLp 2 (-gradient u z, (1 : ℝ)))) ∧
    (inducedMetric (fun y => WithLp.toLp 2 (y, u y)) z b =
      Matrix.of fun i j =>
        (if i = j then 1 else 0) + fderiv ℝ u z (b i) * fderiv ℝ u z (b j)) ∧
    ((inducedMetric (fun y => WithLp.toLp 2 (y, u y)) z b)⁻¹ =
      Matrix.of fun i j =>
        (if i = j then 1 else 0) -
          fderiv ℝ u z (b i) * fderiv ℝ u z (b j) / (1 + ‖gradient u z‖ ^ 2)) ∧
    meanCurvatureVector (fun y => WithLp.toLp 2 (y, u y)) z b =
      ((∑ i, ∑ j, ((if i = j then 1 else 0) -
            fderiv ℝ u z (b i) * fderiv ℝ u z (b j) / (1 + ‖gradient u z‖ ^ 2)) *
          fderiv ℝ (fderiv ℝ u) z (b i) (b j)) / Real.sqrt (1 + ‖gradient u z‖ ^ 2)) •
        ((Real.sqrt (1 + ‖gradient u z‖ ^ 2))⁻¹ • WithLp.toLp 2 (-gradient u z, (1 : ℝ))) := by
  have hd : DifferentiableAt ℝ u z := hu.differentiableAt (by simp)
  have hs : 0 < 1 + ‖gradient u z‖ ^ 2 := by positivity
  have hW : Real.sqrt (1 + ‖gradient u z‖ ^ 2) * Real.sqrt (1 + ‖gradient u z‖ ^ 2) =
      1 + ‖gradient u z‖ ^ 2 := Real.mul_self_sqrt hs.le
  have hk : ∀ t : ℝ, t / (1 + ‖gradient u z‖ ^ 2) =
      t / Real.sqrt (1 + ‖gradient u z‖ ^ 2) * (Real.sqrt (1 + ‖gradient u z‖ ^ 2))⁻¹ := by
    intro t
    rw [← div_eq_mul_inv, div_div, hW]
  have hA : ∀ v w : D,
      secondFundamentalForm (fun y => WithLp.toLp 2 (y, u y)) z v w =
        (fderiv ℝ (fderiv ℝ u) z v w / Real.sqrt (1 + ‖gradient u z‖ ^ 2)) •
          ((Real.sqrt (1 + ‖gradient u z‖ ^ 2))⁻¹ •
            WithLp.toLp 2 (-gradient u z, (1 : ℝ))) := by
    intro v w
    rw [secondFundamentalForm, (secondFundamentalForm_graph u z hu v w).2, inverse_graph_apply,
      adjoint_fderiv_apply, hk, smul_smul, ← WithLp.toLp_smul, Prod.smul_mk, smul_neg,
      smul_eq_mul, mul_one]
  have hg : inducedMetric (fun y => WithLp.toLp 2 (y, u y)) z b =
      Matrix.of fun i j =>
        (if i = j then 1 else 0) + fderiv ℝ u z (b i) * fderiv ℝ u z (b j) := by
    ext i j
    rw [inducedMetric, Matrix.of_apply, Matrix.of_apply, fderiv_graph_apply hd,
      fderiv_graph_apply hd, WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      Real.inner_apply, orthonormal_iff_ite.mp b.orthonormal]
  have hinv : (inducedMetric (fun y => WithLp.toLp 2 (y, u y)) z b)⁻¹ =
      Matrix.of fun i j =>
        (if i = j then 1 else 0) -
          fderiv ℝ u z (b i) * fderiv ℝ u z (b j) / (1 + ‖gradient u z‖ ^ 2) := by
    rw [hg]
    apply Matrix.inv_eq_right_inv
    ext i j
    have hx := sum_fderiv_mul_self u z b
    have hfac : ∑ k, fderiv ℝ u z (b i) * fderiv ℝ u z (b k) *
        (fderiv ℝ u z (b k) * fderiv ℝ u z (b j) / (1 + ‖gradient u z‖ ^ 2)) =
        fderiv ℝ u z (b i) * fderiv ℝ u z (b j) / (1 + ‖gradient u z‖ ^ 2) *
          ∑ k, fderiv ℝ u z (b k) * fderiv ℝ u z (b k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, add_mul, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hfac, hx]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
    ring
  refine ⟨hA, hg, hinv, ?_⟩
  rw [meanCurvatureVector, hinv]
  simp only [hA, Matrix.of_apply, smul_smul, ← Finset.sum_smul, Finset.sum_div, mul_div_assoc]
  congr 1
  simp only [Finset.sum_mul, mul_assoc]

end RicciFlow.MeanCurvatureFlow.GraphMeanCurvature
