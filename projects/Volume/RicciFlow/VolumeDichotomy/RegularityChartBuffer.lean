/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.DirectionalDerivative

/-! # A genuine doubled closed ball inside the actual chart target -/
noncomputable section
open Set Metric DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The chart buffer is chosen from topology alone, before every heat test,
time band, kernel and scale. -/
theorem exists_regularity_chart_buffer (α : M) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ closedBall
      (toEuclidean (E := E) (extChartAt 𝓘(ℝ, E) α α)) (2 * R),
      (toEuclidean (E := E)).symm z ∈ (extChartAt 𝓘(ℝ, E) α).target := by
  let c := toEuclidean (E := E) (extChartAt 𝓘(ℝ, E) α α)
  let U := (toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) α).target
  have hU : IsOpen U := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) α).preimage
    (toEuclidean (E := E)).symm.continuous
  have hc : c ∈ U := by
    simpa only [U, c, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using
      mem_extChartAt_target (I := 𝓘(ℝ, E)) α
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hc)
  refine ⟨δ/4, by positivity, ?_⟩
  intro z hz
  apply hb
  exact (closedBall_subset_ball (by linarith : 2*(δ/4) < δ)) hz

end RicciFlow.VolumeDichotomy
