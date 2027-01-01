/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Curvature.RicciNorm

/-! Scaling the actual quadratic-form Ricci lower bound. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The quadratic-form Ricci lower bound scales inversely to the metric. -/
theorem RicciBoundedBelow.scaleMetric {g : SmoothRiemannianMetric I M} {κ : ℝ}
    (h : RicciBoundedBelow g κ) (c : ℝ) (hc : 0 < c) :
    RicciBoundedBelow (DifferentialGeometry.scaleMetric c hc g) (κ / c) := by
  intro x v
  rw [scaleMetric_inner, ricciTensor_scaleMetric]
  have he : κ / c * (c * g.inner x v v) = κ * g.inner x v v := by field_simp
  rw [he]
  exact h x v

/-- A nonpositive Ricci lower bound is preserved by enlarging the metric. -/
theorem RicciBoundedBelow.scaleMetric_of_one_le {g : SmoothRiemannianMetric I M} {C : ℝ}
    (h : RicciBoundedBelow g (-C)) (hC : 0 ≤ C) (c : ℝ) (hc : 1 ≤ c) :
    RicciBoundedBelow (DifferentialGeometry.scaleMetric c (zero_lt_one.trans_le hc) g) (-C) := by
  have hs := h.scaleMetric c (zero_lt_one.trans_le hc)
  have hcoef : -C ≤ -C / c := by
    rw [neg_div]
    exact neg_le_neg (div_le_self hC hc)
  intro x v
  have hv : 0 ≤ (DifferentialGeometry.scaleMetric c (zero_lt_one.trans_le hc) g).inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact ((DifferentialGeometry.scaleMetric c (zero_lt_one.trans_le hc) g).pos x v hv).le
  exact (mul_le_mul_of_nonneg_right hcoef hv).trans (hs x v)
end DifferentialGeometry.Geometry.Riemannian.BonnetMyers
