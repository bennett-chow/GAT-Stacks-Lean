/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Manifold
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models

/-! # Curvature scale of flat Euclidean space -/
noncomputable section
open scoped Manifold
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

@[simp] theorem riemannCurvatureNorm_euclidean (x : E) :
    riemannCurvatureNorm euclideanMetric x = 0 := by
  unfold riemannCurvatureNorm
  rw [Geometry.euclideanMetric_metricRm04At_eq_zero,
    (Tensor0SBundle.normSq0S_eq_zero_iff _ _ _ _).mpr rfl,
    Real.sqrt_zero]

@[simp] theorem regularityScale_euclidean (x : E) : regularityScale euclideanMetric x = 1 := by
  unfold regularityScale
  simpa only [funext riemannCurvatureNorm_euclidean] using
    RegularityScale.cappedRadius_univ_zero (riemannianEDistOf euclideanMetric) x

end DifferentialGeometry
