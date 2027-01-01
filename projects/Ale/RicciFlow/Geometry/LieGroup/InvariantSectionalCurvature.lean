/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InvariantCurvature
import DifferentialGeometry.Geometry.Curvature.SectionalContraction
import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Sectional curvature of a left-invariant metric

The actual sectional curvature on every two-plane is bounded by six times the
square of the bracket constant. Orthonormalization uses the supplied Riemannian
metric, independently of the ambient manifold model norm.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- Sectional curvature of the constructed metric is bounded on every genuine
two-plane. The bracket and curvature use their actual geometric definitions. -/
theorem abs_sectionalCurvature_le
    (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hbracket : ∀ x y : GroupLieAlgebra I G,
      Real.sqrt (c.inner ⁅x, y⁆ ⁅x, y⁆) ≤
        κ * Real.sqrt (c.inner x x) * Real.sqrt (c.inner y y))
    (g : G) (v w : TangentSpace I g) (hvw : LinearIndependent ℝ ![v, w]) :
    |sectionalCurvature (leftInvariantMetric c) g v w| ≤ 6 * κ ^ 2 := by
  let metric := leftInvariantMetric c
  have hon (a b : TangentSpace I g) (ha : metric.inner g a a = 1)
      (hb : metric.inner g b b = 1) (hab : metric.inner g a b = 0) :
      |sectionalCurvature metric g a b| ≤ 6 * κ ^ 2 := by
    rw [sectionalCurvature_eq_riemann, ha, hb, hab]
    simp only [one_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, div_one]
    have hcs := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
      metric g a (riemannOp (LeviCivita metric) g a b b)
    rw [ha, Real.sqrt_one, one_mul] at hcs
    have hR := sqrt_inner_riemannOp_le c hκ hbracket g a b b
    change Real.sqrt (metric.inner g _ _) ≤
      6 * κ ^ 2 * Real.sqrt (metric.inner g a a) * Real.sqrt (metric.inner g b b) *
        Real.sqrt (metric.inner g b b) at hR
    rw [ha, hb, Real.sqrt_one, mul_one, mul_one, mul_one] at hR
    exact hcs.trans hR
  obtain ⟨a, b, ha, hb, hab, heq⟩ :=
    exists_orthonormal_pair_sectional_quotient metric g v w hvw
  have h := hon a b ha hb hab
  rw [sectionalCurvature_eq_metricRm04StandardAt_div, ha, hb, hab] at h
  simp only [one_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, div_one] at h
  rw [sectionalCurvature_eq_metricRm04StandardAt_div, ← heq]
  exact h

end LieGroup
