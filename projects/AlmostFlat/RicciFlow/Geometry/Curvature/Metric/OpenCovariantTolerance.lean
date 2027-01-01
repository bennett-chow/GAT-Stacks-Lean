/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Metric.CovariantTolerance
import RicciFlow.Geometry.Metric.Coordinates.OpenChartJets
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Restriction
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! # Reference covariant tolerances on actual open comparison domains

The candidate exists only on U. Scalar jets and reference curvature values are
identified with the original ambient chart by genuine open-germ naturality.
-/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open ChartedSpace IsManifold

namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- Scalar derivatives of every finite order commute with restriction on the
restricted chart target, because the scalar functions agree on an open germ. -/
theorem iteratedFDeriv_metricScalarAt_restrictOpen
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : TopologicalSpace.Opens M)
    (α : U) {y : E} (hy : y ∈ (chartAt E α).target) (j : ℕ) :
    iteratedFDeriv ℝ j
      (fun z => metricScalarAt (g.restrictOpen U) ((extChartAt 𝓘(ℝ, E) α).symm z)) y =
    iteratedFDeriv ℝ j
      (fun z => metricScalarAt g ((extChartAt 𝓘(ℝ, E) (α : M)).symm z)) y := by
  have he : (fun z => metricScalarAt (g.restrictOpen U) ((extChartAt 𝓘(ℝ, E) α).symm z))
      =ᶠ[𝓝 y] (fun z => metricScalarAt g ((extChartAt 𝓘(ℝ, E) (α : M)).symm z)) := by
    filter_upwards [(chartAt E α).open_target.mem_nhds hy] with z hz
    rw [metricScalarAt_restrictOpen, extChartAt_opens_symm_coe U α (by simpa using hz)]
  exact (he.iteratedFDeriv ℝ j).self_of_nhds

/-- An actual metric on the open comparison domain has controlled scalar jets
from four reference covariant orders, without any global metric extension. -/
theorem metricScalarAt_open_covariant_uniform_tolerance
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : TopologicalSpace.Opens M)
    [SigmaCompactSpace U] (α : U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (y : E), y ∈ K →
      (∑ q ∈ Finset.range 5, metricDerivNorm q g (g₀.restrictOpen U)
        (g₀.restrictOpen U) ((extChartAt 𝓘(ℝ, E) α).symm y)) < δ →
      ∀ j ≤ 2, ‖iteratedFDeriv ℝ j
        (fun z => metricScalarAt g ((extChartAt 𝓘(ℝ, E) α).symm z)) y -
        iteratedFDeriv ℝ j
        (fun z => metricScalarAt g₀ ((extChartAt 𝓘(ℝ, E) (α : M)).symm z)) y‖ < ε := by
  obtain ⟨δ, hδ, ht⟩ := metricScalarAt_covariant_uniform_tolerance
    (g₀.restrictOpen U) α hK hKU ε hε
  refine ⟨δ, hδ, fun g y hy hc j hj => ?_⟩
  have h := ht g y hy hc j hj
  rwa [iteratedFDeriv_metricScalarAt_restrictOpen g₀ U α (hKU hy) j] at h

/-- Actual Riemann tensor error on U is measured with the restricted reference
metric. Both tensors live in the same fiber; no candidate extension is required. -/
theorem metricRm04At_open_covariant_uniform_reference_norm_tolerance
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : TopologicalSpace.Opens M)
    [SigmaCompactSpace U] (α : U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (y : E), y ∈ K →
      (∑ q ∈ Finset.range 3, metricDerivNorm q g (g₀.restrictOpen U)
        (g₀.restrictOpen U) ((extChartAt 𝓘(ℝ, E) α).symm y)) < δ →
      Real.sqrt (normSq0S (g₀.restrictOpen U) ((extChartAt 𝓘(ℝ, E) α).symm y) 4
        (metricRm04At g ((extChartAt 𝓘(ℝ, E) α).symm y) -
          metricRm04At (g₀.restrictOpen U) ((extChartAt 𝓘(ℝ, E) α).symm y))) < ε :=
  metricRm04At_covariant_uniform_reference_norm_tolerance (g₀.restrictOpen U) α hK hKU ε hε

/-- Own-metric curvature norm values on U obey a reference-covariant tolerance;
the reference output is the ambient value at the same point. -/
theorem curvDerivNorm_zero_open_covariant_uniform_tolerance
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : TopologicalSpace.Opens M)
    [SigmaCompactSpace U] (α : U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (y : E), y ∈ K →
      (∑ q ∈ Finset.range 3, metricDerivNorm q g (g₀.restrictOpen U)
        (g₀.restrictOpen U) ((extChartAt 𝓘(ℝ, E) α).symm y)) < δ →
      |curvDerivNorm 0 g ((extChartAt 𝓘(ℝ, E) α).symm y) -
        curvDerivNorm 0 g₀ ((extChartAt 𝓘(ℝ, E) (α : M)).symm y)| < ε := by
  obtain ⟨δ, hδ, ht⟩ := curvDerivNorm_zero_covariant_uniform_tolerance
    (g₀.restrictOpen U) α hK hKU ε hε
  refine ⟨δ, hδ, fun g y hy hc => ?_⟩
  have h := ht g y hy hc
  rwa [curvDerivNorm_restrictOpen,
    extChartAt_opens_symm_coe U α (by simpa using hKU hy)] at h

end DifferentialGeometry.Geometry.Curvature
