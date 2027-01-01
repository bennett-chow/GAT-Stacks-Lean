/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # A compact subset of an open Riemannian ball has a strict radial margin -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Compact support inside an open metric ball leaves a strictly smaller
positive radius. No completeness or global finiteness of distance is needed. -/
theorem exists_pos_lt_ball_radius_of_isCompact
    (g : SmoothRiemannianMetric I M) (p : M) {K : Set M} (hK : IsCompact K)
    {rho : ℝ} (hrho : 0 < rho) (hKrho : K ⊆ riemannianBallOf g p rho) :
    ∃ r : ℝ, 0 < r ∧ r < rho ∧ K ⊆ riemannianBallOf g p r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨rho / 2, half_pos hrho, half_lt_self hrho, empty_subset _⟩
  have hfinite : ∀ x ∈ K, riemannianEDistOf g p x ≠ ⊤ :=
    fun x hx => ne_top_of_lt (hKrho hx)
  have hc : ContinuousOn (fun x => (riemannianEDistOf g p x).toReal) K := by
    intro x hx
    have hc := (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g p)
    exact ((ENNReal.continuousAt_toReal (hfinite x hx)).comp hc.continuousAt).continuousWithinAt
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hc
  have hxrho : (riemannianEDistOf g p x).toReal < rho :=
    ENNReal.toReal_lt_of_lt_ofReal (hKrho hx)
  obtain ⟨r, hxr, hrrho⟩ := exists_between hxrho
  refine ⟨r, ENNReal.toReal_nonneg.trans_lt hxr, hrrho, fun y hy => ?_⟩
  exact (ENNReal.lt_ofReal_iff_toReal_lt (hfinite y hy)).mpr ((hmax hy).trans_lt hxr)

end RicciFlow.Geometry.Metric
