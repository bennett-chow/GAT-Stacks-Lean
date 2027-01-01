/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Controlled Riemannian midpoints obtained from minimizing curves. -/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian
open BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

/-- A complete Riemannian manifold supplies an actual midpoint between points
at finite controlled distance. No ambient metric midpoint is assumed. -/
theorem exists_riemannian_midpoint_of_edist_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {x y : M} {r : ℝ} (hr : 0 ≤ r)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal r) :
    ∃ z : M, riemannianEDistOf g z x ≤ ENNReal.ofReal (r / 2) ∧
      riemannianEDistOf g z y ≤ ENNReal.ofReal (r / 2) := by
  have hlt : riemannianEDistOf g x y < ENNReal.ofReal (r + 1) :=
    hxy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < r + 1)).mpr
      (by linarith))
  obtain ⟨γ, hzero, hend, _, hmin⟩ :=
    exists_distance_parametrized_minimizer_of_isCompact_riemannianClosedBall
      g x y hlt (hg.closedEBall_isCompact x (r + 1))
  let L := (riemannianEDistOf g x y).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hLr : L ≤ r := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hxy).trans_eq
    (ENNReal.toReal_ofReal hr)
  have hhalf : L / 2 ∈ Icc 0 L := ⟨by positivity, by linarith⟩
  have hx := hmin (L / 2) hhalf 0 ⟨le_rfl, hL⟩
  have hy := hmin (L / 2) hhalf L ⟨hL, le_rfl⟩
  rw [hzero, sub_zero, abs_of_nonneg (by positivity : 0 ≤ L / 2)] at hx
  rw [hend, abs_of_nonpos (by linarith : L / 2 - L ≤ 0)] at hy
  refine ⟨γ (L / 2), ?_, ?_⟩
  · exact hx.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · exact hy.le.trans (ENNReal.ofReal_le_ofReal (by linarith))

end DifferentialGeometry.Geometry.Riemannian
