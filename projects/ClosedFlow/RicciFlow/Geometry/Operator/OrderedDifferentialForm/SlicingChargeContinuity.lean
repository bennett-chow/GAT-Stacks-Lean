/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingCharge
import RicciFlow.Analysis.Parabolic.WithinHeatResidual
import RicciFlow.Geometry.Operator.Hessian.NormContinuity

/-! # Actual joint continuity of the common ordinary slicing charge

This supplies the Borel density for the single changing-volume spacetime
measure. The original source and its actual coordinate family produce the
regularity; no independent charge-measurability hypothesis is imposed.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator RicciFlow.Geometry.Metric.Family
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- Smooth original coordinates on the original regular band produce joint
continuity of the entire scalar-and-two-prefix ordinary density, including
critical points and both closed time faces. -/
theorem IsSolutionOn.twoCoordinateSlicingCharge_continuousOn
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (y : Fin 2 → ℝ → M → ℝ)
    (hJ : Icc (-4 : ℝ) (-1 / 2) ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc (-4 : ℝ) (-1 / 2) ×ˢ (univ : Set M)))
    {b : ℝ} (hb : 0 < b) :
    ContinuousOn (Function.uncurry (twoCoordinateSlicingCharge S.base.metric y b))
      (Icc (-4 : ℝ) (-1 / 2) ×ˢ univ) := by
  let g := S.base.metric
  let D := Icc (-4 : ℝ) (-1 / 2)
  have hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hmetric := hg.contMDiffOn
  have hU1 := regularizedGradientLength_contMDiffOn g (y 0) hg (hy 0) hb
  have hU2 := regularizedOrderedTwoJacobian_contMDiffOn g y hg hy hb
  have hHc (i : Fin 2) : ContinuousOn (fun z : ℝ × M =>
      normSq0S (g z.1) z.2 2 (hessTensorAt (g z.1) (y i z.1) z.2)) (D ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc (by norm_num)) hmetric
      (hS.smoothMetric.metricTensor_cont.mono (hJ.trans J.regular_subset)) (y i) (hy i)
  have hR1c := (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc (by norm_num))
    hmetric hU1).continuousOn
  have hR2c := (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc (by norm_num))
    hmetric hU2).continuousOn
  have hQ1c : ContinuousOn
      (Function.uncurry (orderedOneJacobianHeatCharge g (y 0) (-4) (-1 / 2) b))
      (D ×ˢ univ) := hR1c.neg.congr (fun _ _ => rfl)
  have hQ2c : ContinuousOn
      (Function.uncurry (orderedTwoJacobianHeatCharge g y (-4) (-1 / 2) b))
      (D ×ˢ univ) :=
    (((continuousOn_const (c := (2 : ℝ))).mul ((hHc 0).add (hHc 1))).sub hR2c).congr
      (fun _ _ => rfl)
  have hSc := (contMDiffOn_scalar_of_joint_metric_normed g hmetric).continuousOn
  exact ((((hSc.abs.mul hU2.continuousOn).add hQ1c).add hQ2c).congr (fun _ _ => rfl))
end DifferentialGeometry.PDE.RicciFlow
