/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the relative volumes in the incoming flow.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointjacobian

/-! # Relative volume under transport of the metric

The same map pulls back the metrics at both times. The absolute determinant
in the chart density therefore cancels in their ratio.
-/

noncomputable section

open Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

open private jacobian_density jacobian_pos from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointjacobian

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {M V : Type*} [TopologicalSpace M] [TopologicalSpace V] [ChartedSpace F M]
    [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ M] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space M] [T2Space V] [SigmaCompactSpace M] [SigmaCompactSpace V]

local notation "II" => 𝓘(ℝ, F)

/-- The relative volume of the transported family is the pullback of the
relative volume of the original family, using time a as the reference. -/
theorem transport_density (j : M → V)
    {h : ℝ → SmoothRiemannianMetric II V} {g : ℝ → SmoothRiemannianMetric II M}
    (ht : nativeDiscPointTransport j h g) (a b : ℝ) (x : M) :
    riemannianVolumeDensity (g a) (g b) x = riemannianVolumeDensity (h a) (h b) (j x) := by
  have ha := jacobian_density (g a) (h a) j (ht a) x
  have hb := jacobian_density (g b) (h b) j (ht b) x
  have hp := jacobian_pos (g a) x
  rw [ha] at hp
  have hn := (pos_of_mul_pos_left hp (jacobian_pos (h a) (j x)).le).ne'
  rw [riemannianVolumeDensity_apply_of_mem_chart_source (g a) (g b) x (mem_chart_source F x),
    riemannianVolumeDensity_apply_of_mem_chart_source (h a) (h b) (j x) (mem_chart_source F (j x)),
    hb, ha, mul_div_mul_left _ _ hn]

end MMPCheck
end
