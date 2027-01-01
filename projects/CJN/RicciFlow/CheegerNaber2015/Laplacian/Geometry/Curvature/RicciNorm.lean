/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Curvature.Scaling
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBound
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! Canonical Ricci norm scaling and the induced quadratic-form Ricci lower bound. -/

noncomputable section
open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The canonical norm of the actual Ricci tensor scales by the inverse metric factor. -/
theorem metricRicci_norm_scale (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (x : M) :
    Real.sqrt (normSq0S (scaleMetric c hc g) x 2 (metricRicciAt (scaleMetric c hc g) x)) =
      c⁻¹ * Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) := by
  rw [metricRicciAt_scaleMetric, normSq0S_scale,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

variable [I.Boundaryless] [T2Space M]
/-- A canonical Ricci tensor-norm bound supplies the corresponding Ricci lower bound. -/
theorem ricciBoundedBelow_of_metricRicci_norm_le
    (g : SmoothRiemannianMetric I M) (C : ℝ)
    (hC : ∀ x, Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) ≤ C) :
    Riemannian.BonnetMyers.RicciBoundedBelow g (-C) := by
  intro x v
  have hv : 0 ≤ g.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g.pos x v hv).le
  have he := abs_apply_le_norm0S g x 2 (metricRicciAt g x) (vec2 v v)
  have hprod : (∏ a : Fin 2, Real.sqrt (g.inner x ((vec2 v v) a) ((vec2 v v) a))) =
      g.inner x v v := by
    simp only [Fin.prod_univ_two, vec2]
    exact Real.mul_self_sqrt hv
  rw [hprod, metricRicciAt_apply_eq_ricciTensor] at he
  have hh := he.trans (mul_le_mul_of_nonneg_right (hC x) hv)
  simpa only [neg_mul] using (abs_le.mp hh).1
end DifferentialGeometry.Geometry.Curvature
