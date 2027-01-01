/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Coordinates.CovariantChartJets
import RicciFlow.Geometry.Curvature.Metric.ScalarJetTolerance
import RicciFlow.Geometry.Curvature.Metric.RiemannTensorTolerance
import RicciFlow.Geometry.Curvature.Metric.CurvatureNormTolerance

/-! # Curvature tolerances from actual reference covariant metric norms

These are three distinct outputs of the same metric-input bridge: scalar jets,
reference-measured tensor error, and the difference of own-metric norm values.
-/

noncomputable section
open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric
open ChartedSpace IsManifold

namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Reference covariant metric differences through order four control every
literal scalar chart derivative through order two, uniformly for all candidates. -/
theorem metricScalarAt_covariant_uniform_tolerance
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : E), y ∈ K →
      (∑ q ∈ Finset.range 5,
        metricDerivNorm q g g₀ g₀ ((extChartAt 𝓘(ℝ, E) α).symm y)) < δ →
      ∀ j ≤ 2, ‖iteratedFDeriv ℝ j
        (fun z => metricScalarAt g ((extChartAt 𝓘(ℝ, E) α).symm z)) y -
        iteratedFDeriv ℝ j
        (fun z => metricScalarAt g₀ ((extChartAt 𝓘(ℝ, E) α).symm z)) y‖ < ε := by
  obtain ⟨η, hη, ht⟩ := metricScalarAt_chart_uniform_tolerance g₀ α hK hKU ε hε
  obtain ⟨δ, hδ, hb⟩ := chartGramPi_covariant_uniform_tolerance g₀ α hK hKU 4 η hη
  exact ⟨δ, hδ, fun g y hy hc => ht g y hy (hb g g₀ y hy hc)⟩

/-- Reference covariant metric differences through order two control the actual
Riemann tensor difference measured in the reference metric. -/
theorem metricRm04At_covariant_uniform_reference_norm_tolerance
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : E), y ∈ K →
      (∑ q ∈ Finset.range 3,
        metricDerivNorm q g g₀ g₀ ((extChartAt 𝓘(ℝ, E) α).symm y)) < δ →
      Real.sqrt (normSq0S g₀ ((extChartAt 𝓘(ℝ, E) α).symm y) 4
        (metricRm04At g ((extChartAt 𝓘(ℝ, E) α).symm y) -
          metricRm04At g₀ ((extChartAt 𝓘(ℝ, E) α).symm y))) < ε := by
  obtain ⟨η, hη, ht⟩ := metricRm04At_chart_uniform_reference_norm_tolerance g₀ α hK hKU ε hε
  obtain ⟨δ, hδ, hb⟩ := chartGramPi_covariant_uniform_tolerance g₀ α hK hKU 2 η hη
  exact ⟨δ, hδ, fun g y hy hc => ht g y hy (hb g g₀ y hy hc)⟩

/-- Reference covariant metric differences through order two control the
curvature norm values, each measured in its own metric, including flat points. -/
theorem curvDerivNorm_zero_covariant_uniform_tolerance
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : E), y ∈ K →
      (∑ q ∈ Finset.range 3,
        metricDerivNorm q g g₀ g₀ ((extChartAt 𝓘(ℝ, E) α).symm y)) < δ →
      |curvDerivNorm 0 g ((extChartAt 𝓘(ℝ, E) α).symm y) -
        curvDerivNorm 0 g₀ ((extChartAt 𝓘(ℝ, E) α).symm y)| < ε := by
  obtain ⟨η, hη, ht⟩ := curvDerivNorm_zero_chart_uniform_tolerance g₀ α hK hKU ε hε
  obtain ⟨δ, hδ, hb⟩ := chartGramPi_covariant_uniform_tolerance g₀ α hK hKU 2 η hη
  exact ⟨δ, hδ, fun g y hy hc => ht g y hy (hb g g₀ y hy hc)⟩

end DifferentialGeometry.Geometry.Curvature
