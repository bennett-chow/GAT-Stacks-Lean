/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.OneJacobianHeat
import RicciFlow.Geometry.Flow.RicciFlow.SolutionInterval

/-! # A common ordinary original-coordinate slicing charge

Both prefixes and the scalar term use one fixed closed time band for every
within-derivative. This retains critical points and makes the charge a single
row density rather than a ball-dependent expression.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The first-prefix ordinary charge is the negative actual heat residual. -/
def orderedOneJacobianHeatCharge (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) (c d b t : ℝ) (x : M) : ℝ :=
  -(derivWithin (fun r => regularizedGradientLength g u b r x) (Icc c d) t -
    laplacian (LeviCivita (g t)) (g t) (regularizedGradientLength g u b t) x)

/-- The actual scalar and two prefix charges, all defined on the same fixed
macroscopic closed band. No kernel, auxiliary normalizer or chosen ball
enters this ordinary density. -/
def twoCoordinateSlicingCharge (g : ℝ → SmoothRiemannianMetric I M)
    (y : Fin 2 → ℝ → M → ℝ) (b t : ℝ) (x : M) : ℝ :=
  |DifferentialGeometry.Geometry.Curvature.metricScalarAt (g t) x| *
      regularizedOrderedTwoJacobian g y b t x +
    orderedOneJacobianHeatCharge g (y 0) (-4) (-1 / 2) b t x +
      orderedTwoJacobianHeatCharge g y (-4) (-1 / 2) b t x

variable [T2Space M] [I.Boundaryless]

/-- The original Ricci-flow/caloric data make all three summands
nonnegative. No charge inequality or noncriticality is an assumption. -/
theorem twoCoordinateSlicingCharge_nonneg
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
    0 ≤ twoCoordinateSlicingCharge S.base.metric y b t x := by
  have hg := hS.isRicciFlowOn_Icc
    (hS.smoothMetric.locallySmoothOn_of_subset_regular hJ)
    (hJ.trans J.regular_subset) (Ioo_subset_Icc_self.trans hJ)
  have h1 := regularizedGradientLength_heat_nonpos S.base.metric (y 0)
    (-4) (-1 / 2) (by norm_num) hg (hy 0) (hheat 0) hb t ht x
  have h2 := (hS.orderedTwoJacobianHeatCharge_dominates y
    (by norm_num : (-4 : ℝ) < -1 / 2) hJ hy hheat hb t ht x).2
  exact add_nonneg
    (add_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (neg_nonneg.mpr h1)) h2
end RicciFlow.Geometry.Operator
