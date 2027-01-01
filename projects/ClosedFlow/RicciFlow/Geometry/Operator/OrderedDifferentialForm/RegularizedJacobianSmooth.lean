/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.ActualJacobianHeat
import RicciFlow.Geometry.Operator.Gradient.FamilyPairing
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Joint smoothness of the actual positive coarea-Jacobian regularization

This supplies the test in the signed weighted heat balance from the actual
two coordinate functions. Critical points remain in the original time band.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Matrix
namespace RicciFlow.Geometry.Operator
variable {n : ℕ} {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual Gram determinant is nonnegative, including at critical points. -/
theorem spatialTwoScalarGram_det_nonneg
    (g : SmoothRiemannianMetric I M) (f h : M → ℝ) (x : M) :
    0 ≤ (spatialTwoScalarGram g f h x).det := by
  have hh := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x
    (gradientFun g f x) (gradientFun g h x)
  simp only [spatialTwoScalarGram, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    g.symm x (gradientFun g h x) (gradientFun g f x)]
  nlinarith only [hh]

end RicciFlow.Geometry.Operator

namespace DifferentialGeometry.PDE.RicciFlow
variable {n : ℕ} {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- Actual coordinate smoothness and a regular original solution slab
produce joint smoothness of the regularized actual spatial Jacobian. -/
theorem IsSolutionOn.regularized_spatial_jacobian_contMDiffOn
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (y : Fin 2 → ℝ → M → ℝ) {c d : ℝ} (hJ : Icc c d ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc c d ×ˢ (univ : Set M)))
    {η : ℝ} (hη : 0 < η) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => Real.sqrt
        ((spatialTwoScalarGram (S.base.metric p.1) (y 0 p.1) (y 1 p.1) p.2).det + η))
      (Icc c d ×ˢ univ) := by
  have hg : LocallySmoothOn S.base.metric (Icc c d) :=
    hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hp (i j : Fin 2) := contMDiffOn_gradient_pairing_family
    S.base.metric hg (hy i) (hy j)
  have hdet : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M =>
        (spatialTwoScalarGram (S.base.metric p.1) (y 0 p.1) (y 1 p.1) p.2).det)
      (Icc c d ×ˢ univ) := by
    simpa only [spatialTwoScalarGram, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.mul_apply] using
      ((hp 0 0).mul (hp 1 1)).sub ((hp 0 1).mul (hp 1 0))
  intro p hp
  have hpos := add_pos_of_nonneg_of_pos
    (spatialTwoScalarGram_det_nonneg (S.base.metric p.1) (y 0 p.1) (y 1 p.1) p.2) hη
  exact (Real.contDiffAt_sqrt hpos.ne').comp_contMDiffWithinAt
    (f := fun z : ℝ × M =>
      (spatialTwoScalarGram (S.base.metric z.1) (y 0 z.1) (y 1 z.1) z.2).det + η)
    ((hdet p hp).add (contMDiffWithinAt_const (c := η)))

end DifferentialGeometry.PDE.RicciFlow
