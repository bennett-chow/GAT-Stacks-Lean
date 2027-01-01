/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.TwoCoordinateHessianHeat
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.JacobianIdentity
import RicciFlow.Geometry.Flow.RicciFlow.SolutionInterval
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Bamler.Structure.Splitting

/-! # Actual original-row two-coordinate Jacobian heat production

The source is the original solution, its original two coordinate functions,
and a closed regular time band. The displayed Jacobian is exactly the one
used in scalar coarea. No heat inequality or Hessian residual is assumed.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {n : ℕ} {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The regularized actual coarea Jacobian of a caloric pair satisfies the
original closed-band heat inequality with its two actual Hessian energies. -/
theorem IsSolutionOn.regularized_two_coordinate_jacobian_heat_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (f : Fin 2 → ℝ → M → ℝ) {c d : ℝ} (hcd : c < d)
    (hJ : Icc c d ⊆ J.regular)
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (Icc c d ×ˢ (univ : Set M)))
    (hheat : ∀ i s, s ∈ Icc c d → ∀ z : M,
      HasDerivWithinAt (fun r => f i r z)
        (laplacian (LeviCivita (S.base.metric s)) (S.base.metric s) (f i s) z)
        (Icc c d) s)
    (x : M) (t : ℝ) (ht : t ∈ Icc c d) {η : ℝ} (hη : 0 < η) :
    derivWithin (fun r => Real.sqrt
        ((spatialTwoScalarGram (S.base.metric r) (f 0 r) (f 1 r) x).det + η))
        (Icc c d) t -
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t)
        (fun z => Real.sqrt
          ((spatialTwoScalarGram (S.base.metric t) (f 0 t) (f 1 t) z).det + η)) x ≤
      normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f 0 t) x) +
      normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f 1 t) x) := by
  have hg := hS.isRicciFlowOn_Icc
    (hS.smoothMetric.locallySmoothOn_of_subset_regular hJ)
    (hJ.trans J.regular_subset) (Ioo_subset_Icc_self.trans hJ)
  have hh := regularized_orderedDifferentialTensor_two_heat_le_hessian
    S.base.metric f c d hcd hg hf hheat x t ht hη
  simpa only [orderedDifferentialTensor_two_normSq_eq_spatialGram] using hh

end DifferentialGeometry.PDE.RicciFlow
