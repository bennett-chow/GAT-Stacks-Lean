/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Tensor.RSTensor.Algebra.Contraction
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.Tensor02
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.Expansion

/-!
# The intrinsic metric of vector evaluation tensors

The canonical covector-evaluation representation of a tangent vector has exactly
its Riemannian fibre pairing. This uses the existing tensor pairing, including
its lowering convention. No boundary, compactness or positive-dimension assumption
is needed.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology BigOperators InnerProductSpace
namespace DifferentialGeometry.TensorMetric
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private lemma vector_component (g : SmoothRiemannianMetric I M)
    (x : M) (v : TangentSpace I x) (n : ℕ) (e : Fin n → TangentSpace I x)
    (K : Fin 1 → Fin n) (J : Fin 0 → Fin n) :
    fiberNormSqComponent g x 1 0 (interiorProduct 0 x v) n e K J =
      g.inner x (e (K 0)) v := by
  unfold fiberNormSqComponent
  rw [show Tensor0SSpace.eval
      ((interiorProduct 0 x v) _) _ = _ from interior_product_apply 0 x v _ _]
  change (∏ k : Fin 1, g.inner x (e (K k))
    ((Fin.cons v (fun k : Fin 0 => e (J k)) : Fin 1 → TangentSpace I x) k)) = _
  simp

/-- Evaluation of covectors identifies vectors isometrically with rank-(1,0) tensors. -/
theorem tensorInnerPointwise_interiorProduct_zero
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    tensorInnerPointwise g 1 0 x
      (TensorRSSpace.toModel (interiorProduct 0 x v))
      (TensorRSSpace.toModel (interiorProduct 0 x w)) = g.inner x v w := by
  classical
  obtain ⟨n, e, bse, hn, hbse, horth, _, hrepr, _⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum g x
  rw [tensorInnerPointwise_eq_sum_componentS_mul g 1 0 x e bse hn hbse horth]
  simp_rw [vector_component]
  simp only [Fintype.sum_unique]
  rw [sum_fin_one_fun]
  have h := congrArg (fun u => g.inner x u w) (hrepr v).symm
  simpa only [map_sum, sum_apply, map_smul,
    smul_apply, smul_eq_mul] using h
end DifferentialGeometry.TensorMetric
end
