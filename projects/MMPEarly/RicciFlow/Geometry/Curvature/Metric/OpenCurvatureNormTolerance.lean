/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Coordinates.OpenChartJets
import RicciFlow.Geometry.Curvature.Metric.CurvatureNormTolerance
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Restriction

/-! # Curvature norm control for metrics defined only on an open comparison domain

The candidate is an actual metric on U. Only the fixed reference metric is
ambient, and the original reference Gram jets are those of its ambient chart.
-/

noncomputable section
open Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Tensor.Coordinates ChartedSpace IsManifold
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- A reference-only tolerance controls the own-metric curvature norm for every
candidate defined just on the open comparison domain; no extension is an input.
The reference input and output are expressed in the original ambient chart. -/
theorem curvDerivNorm_zero_open_chart_uniform_tolerance
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : TopologicalSpace.Opens M) (α : U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (y : E), y ∈ K →
      (∀ j ≤ 2, ‖iteratedFDeriv ℝ j (chartGramPi g α) y -
        iteratedFDeriv ℝ j (chartGramPi g₀ (α : M)) y‖ < δ) →
      |curvDerivNorm 0 g ((extChartAt 𝓘(ℝ, E) α).symm y) -
        curvDerivNorm 0 g₀ ((extChartAt 𝓘(ℝ, E) (α : M)).symm y)| < ε := by
  obtain ⟨δ, hδ, ht⟩ := curvDerivNorm_zero_chart_uniform_tolerance
    (g₀.restrictOpen U) α hK hKU ε hε
  refine ⟨δ, hδ, fun g y hy hc => ?_⟩
  have hin : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (chartGramPi g α) y -
      iteratedFDeriv ℝ j (chartGramPi (g₀.restrictOpen U) α) y‖ < δ := by
    intro j hj
    rw [iteratedFDeriv_chartGramPi_restrictOpen g₀ U α (hKU hy) j]
    exact hc j hj
  have hout := ht g y hy hin
  rw [curvDerivNorm_restrictOpen,
    extChartAt_opens_symm_coe U α (by simpa using hKU hy)] at hout
  exact hout

end DifferentialGeometry.Geometry.Curvature
