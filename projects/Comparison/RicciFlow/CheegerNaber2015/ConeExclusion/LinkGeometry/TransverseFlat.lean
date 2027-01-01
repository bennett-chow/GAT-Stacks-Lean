/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.TransverseMetric
import DifferentialGeometry.Geometry.Curvature.RiemannRicciNorm

/-! Vanishing of the full curvature of the three-dimensional cone away from its vertex. -/
noncomputable section
open Manifold
open scoped ContDiff Manifold
namespace Metric.SplitCone
open DifferentialGeometry DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle
variable {k n : ℕ} {Z : Type*} [MetricSpace Z] [CompactSpace Z]
local notation "𝓣" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)

/-- The transverse positive cone on the actual link of (5.13) is flat in dimension three. -/
theorem metricRm04At_transverseMetric_eq_zero (S : SmoothSurfaceLink n k Z)
    (hn : n = k + 3) (x : positiveRadius × Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    metricRm04At (transverseMetric S) x = 0 := by
  let := S.linkAtlas
  let := S.linkManifold
  let g := transverseMetric S
  have hdim : Module.finrank ℝ (TangentSpace 𝓣 x) = 3 := by
    change Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3
    simp
  have hric : metricRicciAt g x = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change metricRicciAt g x v = 0
    have hv : v = vec2 (I := 𝓣) (v 0) (v 1) := by funext i; fin_cases i <;> rfl
    conv_lhs => rw [hv]
    rw [metricRicciAt_apply_eq_ricciTensor, ricciTensor_transverseMetric_eq_zero S hn]
    rfl
  have h := sqrt_normSq_metricRm04_le_ricci_three g x hdim
  rw [metricRicci_apply, hric, (normSq0S_eq_zero_iff g x 2 0).mpr rfl, Real.sqrt_zero,
    mul_zero, metricRm04_apply] at h
  exact (normSq0S_eq_zero_iff g x 4 _).mp (le_antisymm (Real.sqrt_eq_zero'.mp
    (le_antisymm h (Real.sqrt_nonneg _))) (normSq0S_nonneg _ _ _ _))

end Metric.SplitCone
