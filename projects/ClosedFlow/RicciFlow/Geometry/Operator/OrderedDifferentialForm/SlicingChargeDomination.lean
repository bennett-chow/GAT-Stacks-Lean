/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingCharge

/-! # The same ordinary charge dominates both absolute heat residuals

The actual two-form Kato bound is R≤H, so 2H−R dominates |R|.
No Hessian augmentation or different stopping measure is required.
-/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The actual Ricci-flow and caloric coordinates produce joint scalar
and absolute-prefix domination on the same original closed band. -/
theorem IsSolutionOn.twoCoordinateSlicingCharge_dominates_absolute_residuals
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (y : Fin 2 → ℝ → M → ℝ)
    (hJ : Icc (-4 : ℝ) (-1 / 2) ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc (-4 : ℝ) (-1 / 2) ×ˢ (univ : Set M)))
    (hheat : ∀ i t, t ∈ Icc (-4 : ℝ) (-1 / 2) → ∀ x : M,
      HasDerivWithinAt (fun r => y i r x)
        (laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (y i t) x)
        (Icc (-4 : ℝ) (-1 / 2)) t)
    {b : ℝ} (hb : 0 < b) (t : ℝ) (ht : t ∈ Icc (-4 : ℝ) (-1 / 2)) (x : M) :
    |DifferentialGeometry.Geometry.Curvature.metricScalarAt (S.base.metric t) x| *
        regularizedOrderedTwoJacobian S.base.metric y b t x +
      |derivWithin (fun r => regularizedGradientLength S.base.metric (y 0) b r x)
        (Icc (-4 : ℝ) (-1 / 2)) t -
        laplacian (LeviCivita (S.base.metric t)) (S.base.metric t)
          (regularizedGradientLength S.base.metric (y 0) b t) x| +
      |orderedTwoJacobianHeatResidual S.base.metric y (-4) (-1 / 2) b t x| ≤
        twoCoordinateSlicingCharge S.base.metric y b t x := by
  have hg := hS.isRicciFlowOn_Icc
    (hS.smoothMetric.locallySmoothOn_of_subset_regular hJ)
    (hJ.trans J.regular_subset) (Ioo_subset_Icc_self.trans hJ)
  have h1 := regularizedGradientLength_heat_nonpos S.base.metric (y 0)
    (-4) (-1 / 2) (by norm_num) hg (hy 0) (hheat 0) hb t ht x
  have h2 := (hS.orderedTwoJacobianHeatCharge_dominates y
    (by norm_num : (-4 : ℝ) < -1 / 2) hJ hy hheat hb t ht x).1
  rw [abs_of_nonpos h1]
  dsimp only [twoCoordinateSlicingCharge, orderedOneJacobianHeatCharge]
  exact add_le_add le_rfl h2
end DifferentialGeometry.PDE.RicciFlow
