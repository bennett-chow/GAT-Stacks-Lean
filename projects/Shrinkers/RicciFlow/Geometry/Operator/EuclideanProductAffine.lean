/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.EuclideanParallel
import RicciFlow.Geometry.Operator.ProductSlices
import RicciFlow.Geometry.Operator.IntrinsicHessian
import RicciFlow.Geometry.Operator.Laplacian.Product
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Horizontal linear functions on a Euclidean product -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {V F K N : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [J.Boundaryless] [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J ∞ N] [T2Space N]

omit [J.Boundaryless] in
/-- A horizontal linear function has the canonical constant horizontal gradient. -/
theorem gradient_horizontal_linear (h : SmoothRiemannianMetric J N) (a : V) (x : V × N) :
    gradientFun ((euclideanMetric (E := V)).prod h) (fun p : V × N => inner ℝ a p.1) x =
      (a, 0) := by
  have hs : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ (fun p : V × N => inner ℝ a p.1) :=
    ((InnerProductSpace.toDual ℝ V a).contDiff.contMDiff.comp contMDiff_fst)
  have hegrad (p : V) : gradFun (euclideanMetric (E := V)) (fun z => inner ℝ a z) p = a := by
    symm
    apply gradFun_unique
    intro v
    change inner ℝ a v = mfderiv 𝓘(ℝ, V) 𝓘(ℝ) (InnerProductSpace.toDual ℝ V a) p v
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  change gradFun ((euclideanMetric (E := V)).prod h) (fun p : V × N => inner ℝ a p.1) x = _
  rw [gradFun_product_slices _ _ (hs.mdifferentiable (by simp) x)]
  exact Prod.ext (hegrad x.1) (DifferentialGeometry.Geometry.Operator.gradFun_const
    h (inner ℝ a x.1) x.2)

/-- The intrinsic Hessian of a horizontal linear function vanishes. -/
theorem hessTensorAt_horizontal_linear (h : SmoothRiemannianMetric J N) (a : V) (x : V × N) :
    hessTensorAt ((euclideanMetric (E := V)).prod h)
      (fun p : V × N => inner ℝ a p.1) x = 0 := by
  have hs : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ (fun p : V × N => inner ℝ a p.1) :=
    ((InnerProductSpace.toDual ℝ V a).contDiff.contMDiff.comp contMDiff_fst)
  have hg : gradFun ((euclideanMetric (E := V)).prod h)
      (fun p : V × N => inner ℝ a p.1) = (fun _ => (a, 0)) :=
    funext (gradient_horizontal_linear h a)
  ext v
  have hv : DifferentialGeometry.Geometry.Curvature.vec2 (v 0) (v 1) = v := by
    ext i
    fin_cases i <;> simp [DifferentialGeometry.Geometry.Curvature.vec2]
  rw [← hv, hessTensorAt_apply, hessFun_eq_cov_grad _ hs, hg,
    leviCivita_euclidean_product_horizontal_const]
  simp
omit [J.Boundaryless] in
/-- The squared gradient norm equals the Euclidean squared norm of the coefficient. -/
theorem normGradSq_horizontal_linear (h : SmoothRiemannianMetric J N) (a : V) (x : V × N) :
    normGradSqFun ((euclideanMetric (E := V)).prod h)
      (fun p : V × N => inner ℝ a p.1) x = ‖a‖ ^ 2 := by
  change (((euclideanMetric (E := V)).prod h).inner x
    (gradientFun ((euclideanMetric (E := V)).prod h) (fun p : V × N => inner ℝ a p.1) x)
    (gradientFun ((euclideanMetric (E := V)).prod h) (fun p : V × N => inner ℝ a p.1) x)) = _
  rw [gradient_horizontal_linear]
  have hh := SmoothRiemannianMetric.prod_inner (euclideanMetric (E := V)) h x
    (a, 0) (a, 0)
  refine hh.trans ?_
  change inner ℝ a a + h.inner x.2 0 0 = ‖a‖ ^ 2
  simp only [map_zero, add_zero, real_inner_self_eq_norm_sq]

/-- Every horizontal linear function is harmonic for every metric on the other factor. -/
theorem laplacian_horizontal_linear (h : SmoothRiemannianMetric J N) (a : V) (x : V × N) :
    laplacian (LeviCivita ((euclideanMetric (E := V)).prod h))
      ((euclideanMetric (E := V)).prod h) (fun p : V × N => inner ℝ a p.1) x = 0 := by
  classical
  let g := (euclideanMetric (E := V)).prod h
  have hs : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ (fun p : V × N => inner ℝ a p.1) :=
    ((InnerProductSpace.toDual ℝ V a).contDiff.contMDiff.comp contMDiff_fst)
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  rw [laplacian_eq_sum_hessFun g _ hs x B hB]
  apply Finset.sum_eq_zero
  intro i _
  have hh := congrArg (fun T => T (DifferentialGeometry.Geometry.Curvature.vec2 (B i) (B i)))
    (hessTensorAt_horizontal_linear h a x)
  simpa only [hessTensorAt_apply, zero_apply] using hh
end DifferentialGeometry.Geometry.Operator
