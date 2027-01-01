/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.BoundedHeatComparison
import RicciFlow.Analysis.Heat.Evolving.KernelContract

/-! # Bounded uniqueness for the actual kernel heat-solution interface -/
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

/-- The existing complete bounded-difference uniqueness theorem applies directly
to the actual kernel IsHeatSolution interface, without global curvature or
endpoint derivative hypotheses. -/
theorem heatSolution_eq_of_bounded_sub_of_complete
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a ≤ b) (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (S.base.metric t))
    {f : M → ℝ} {u v : ℝ → M → ℝ}
    (hu : IsHeatSolution S.base.metric a b f u) (hv : IsHeatSolution S.base.metric a b f v)
    (hbound : ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, |u t x - v t x| ≤ B) :
    ∀ t ∈ Icc a b, ∀ x, u t x = v t x := by
  apply heat_eq_of_bounded_sub_of_initial_eq_of_complete S hS hab hslab hregular hcomplete
    u v hu.continuous hv.continuous hu.spatialC2 hv.spatialC2
  · intro t ht x
    simpa only [sliceLaplacian, laplacianAt, flowG, SolutionFamily.connection,
      DifferentialGeometry.Geometry.Connection.LeviCivita_eq_leviCivitaConnectionOfMetric]
      using hu.equation t ht x
  · intro t ht x
    simpa only [sliceLaplacian, laplacianAt, flowG, SolutionFamily.connection,
      DifferentialGeometry.Geometry.Connection.LeviCivita_eq_leviCivitaConnectionOfMetric]
      using hv.equation t ht x
  · exact hbound
  · intro x
    exact (hu.initial x).trans (hv.initial x).symm

end RicciFlow.Geometry.Flow
