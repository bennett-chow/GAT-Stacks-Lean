/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.Component
import RicciFlow.Pseudolocality.CurvatureVolume.Solution
import RicciFlow.Geometry.Metric.Family.EndpointRestriction

/-!
# Receiving reduction for the closed curvature-volume theorem

This theorem checks the SolutionOn and component adapter. Its explicit premise
is the curvature-volume provider theorem. The unconditional specialization
is supplied by CurvatureVolume.Theorems.
-/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff
universe u v w
namespace RicciFlow.Pseudolocality

/-- Once the geometric provider is proved, its same constants give the actual
receiving solution theorem, without a connectedness or global-cap assumption.
Only the equation on the open slab and the existing local coefficient extension
convention are required; both closed faces are retained. -/
theorem closed_solution_curvatureVolume_of_provider {n : ℕ}
    (hprovider : ClosedCurvatureVolumePseudolocality.{u, v, w} n) :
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
          CurvatureVolumeEstimate S.base.metric p t₀ T r ε := by
  obtain ⟨ε, δ, hε, hε1, hδ, hδ1, h⟩ := hprovider
  refine ⟨ε, δ, hε, hε1, hδ, hδ1, ?_⟩
  intro E _ _ _ H _ I _ M _ _ _ _ _ hdim D S hS p t₀ T r hT hr hg hslab hreg hi
  let U := connectedComponentOpen (I := I) p
  let : CompactSpace U := connectedComponentOpen_compactSpace (I := I) p
  let : ConnectedSpace U := connectedComponentOpen_connectedSpace (I := I) p
  let Sc := solutionOnRestrictOpen S U
  have hSc : IsSolutionOn Sc := isSolutionOn_restrictOpen S hS U
  have hgc : LocallySmoothOn Sc.base.metric (Icc t₀ (t₀ + T)) :=
    hg.restrictOpen (by linarith) U
  have hflow := hSc.isRicciFlowOn_Icc hgc hslab hreg
  have hout := h E H I U hdim Sc.base.metric (connectedComponentPoint (I := I) p)
    t₀ T r hT hr hflow hi.restrict_component
  exact hout.of_component

/-- Compactness supplies the complete theorem's extra analytic hypotheses,
with no change to its constants and no dependence on the resulting cap. -/
theorem closedCurvatureVolumePseudolocality_of_complete {n : ℕ}
    (hprovider : CompleteCurvatureVolumePseudolocality.{u, v, w} n) :
    ClosedCurvatureVolumePseudolocality.{u, v, w} n := by
  obtain ⟨ε, δ, hε, hε1, hδ, hδ1, h⟩ := hprovider
  refine ⟨ε, δ, hε, hε1, hδ, hδ1, ?_⟩
  intro E _ _ _ H _ I _ M _ _ _ _ _ _ hdim g p t₀ T r hT hr hg hi
  exact h E H I M hdim g p t₀ T r hT hr hg
    (fun t _ => RiemannianMetricComplete.of_compact (g t))
    (hg.exists_uniform_curvature_bound_of_compact (by linarith)) hi

end RicciFlow.Pseudolocality
