/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.StdParabolicInteriorOrderTwo
import RicciFlow.Geometry.Operator.Hessian.FamilyRegularity
import RicciFlow.Geometry.Operator.IntrinsicHessian

/-!
# Joint smoothness of `|∇²u|²` along a Ricci flow

For a Ricci flow `S` and a solution `u` of the heat equation, `(t, x) ↦ |∇²u_t|²_{g_t}(x)` is
smooth on `(D.regular ∩ Du.regular) × M`. The metric family is jointly smooth on the regular
times (`MetricFamilySmoothOn.metricCLMSection_contMDiffOn`), and the chart formula
`∂²u - Γ ∂u` for the Hessian gives joint smoothness of its squared norm
(`RicciFlow.Geometry.Metric.Family.contMDiffOn_hessian_norm_sq`).
-/

open Set Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.HeatGradient
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.StdParabolic

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **Joint smoothness of `|∇²u|²`** on any boundaryless manifold. -/
theorem hessianJointSmoothOn : HessianJointSmoothOn I M := by
  intro D S hS Du u hu
  have hJo : IsOpen (D.regular ∩ Du.regular) := D.regular_isOpen.inter Du.regular_isOpen
  have hg := hS.smoothMetric.metricCLMSection_contMDiffOn
    (J := D.regular ∩ Du.regular) inter_subset_left
  have hu' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      ((D.regular ∩ Du.regular) ×ˢ univ) :=
    hu.jointSmooth.mono (prod_mono inter_subset_right subset_rfl)
  have h := RicciFlow.Geometry.Metric.Family.contMDiffOn_hessian_norm_sq S.base.metric
    hJo.uniqueDiffOn hg hu'
  refine h.congr fun p hp => ?_
  have hf := hu.sliceSmooth p.1 (Du.regular_subset hp.1.2)
  rw [hessNormSq_eq _ hf, hessianSec_eq_hessTensorAt _ hf]

end General

universe u uE

/-- **The joint smoothness child of the order-two interior estimate**, proved. -/
theorem hessianJointSmooth : HessianJointSmoothStatement.{u, uE} := by
  intro E _ _ _ M _ _ _ _ _
  exact hessianJointSmoothOn

end Bamler.StdParabolic
