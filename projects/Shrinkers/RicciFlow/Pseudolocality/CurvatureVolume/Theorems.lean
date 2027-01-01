/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.EuclideanStaticReduction
import RicciFlow.Pseudolocality.CurvatureVolume.ClosedReceiverReduction
import RicciFlow.Geometry.Comparison.Isoperimetry.EuclideanC1

/-! # Curvature-volume pseudolocality and its actual receiving solution interface -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Metric.Family RicciFlow.Geometry.Comparison.Isoperimetry
open scoped Manifold ContDiff
universe u v w
namespace RicciFlow.Pseudolocality

/-- Complete curvature-volume pseudolocality with dimensional constants chosen
before the geometry, the full available closed time window, and no dependence
of the constants on the flow's finite global curvature bound. -/
theorem complete_curvature_volume_pseudolocality {n : ℕ} (hn : 2 ≤ n) :
    CompleteCurvatureVolumePseudolocality.{u, v, w} n :=
  complete_curvature_volume_of_euclidean_isoperimetry hn (euclideanC1Isoperimetric hn)

/-- Closed specialization: completeness and the global slab bound follow from
compactness and the actual smooth flow. They are not extra hypotheses. -/
theorem closed_curvature_volume_pseudolocality {n : ℕ} (hn : 2 ≤ n) :
    ClosedCurvatureVolumePseudolocality.{u, v, w} n :=
  closed_curvature_volume_of_euclidean_isoperimetry hn (euclideanC1Isoperimetric hn)

/-- The actual Bamler receiving interface for SolutionOn, with arbitrary finite
dimensional boundaryless models and possibly disconnected closed manifolds.
Only the physical open-slab equation is required; the two closed faces follow
from the existing local metric-coefficient extension convention. -/
theorem closed_solution_curvature_volume {n : ℕ} (hn : 2 ≤ n) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type w) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [CompactSpace M], Module.finrank ℝ E = n →
        ∀ (D : RealTimeInterval) (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
        ∀ (p : M) (t₀ T r : ℝ), 0 < T → 0 < r →
          LocallySmoothOn S.base.metric (Icc t₀ (t₀ + T)) →
          Icc t₀ (t₀ + T) ⊆ D.carrier → Ioo t₀ (t₀ + T) ⊆ D.regular →
          InitialCurvatureVolume (S.base.metric t₀) p r δ →
          CurvatureVolumeEstimate S.base.metric p t₀ T r ε :=
  closed_solution_curvatureVolume_of_provider (closed_curvature_volume_pseudolocality hn)

end RicciFlow.Pseudolocality
