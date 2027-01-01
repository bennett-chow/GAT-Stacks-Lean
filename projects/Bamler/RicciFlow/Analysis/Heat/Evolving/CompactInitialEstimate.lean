/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Analysis.Parabolic.CompactInitialBarrier
import DifferentialGeometry.Geometry.Connection.LeviCivita.Basic

/-! # The actual supplied closed kernel obeys the compact-data affine estimate -/

noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual evolution of a supplied reviewed kernel stays within A times the
elapsed time of its original smooth test. All heat-equation and joint endpoint
continuity inputs are discharged from that same kernel's continuous-data law. -/
theorem kernelEvolution_initial_test_error_bound
    (g : ℝ → SmoothRiemannianMetric I M) {K : KernelFunction M} {a b s A : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hs : s ∈ Ico a b)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hbound : ∀ t ∈ Icc a b, ∀ x, |sliceLaplacian g t f x| ≤ A) :
    ∀ t ∈ Icc s b, ∀ x, |kernelEvolution g K s f t x - f x| ≤ A * (t - s) := by
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨g, fun t => LeviCivita (g t), fun t => LeviCivita_isMetricCompatible (g t)⟩
  have H := hK.solvesContinuousData s hs f hf.continuous
  apply RicciFlow.Analysis.Parabolic.compact_heat_initial_test_error_bound
    G s b A (kernelEvolution g K s f) f H.continuous H.spatialC2
    (fun t ht x => (H.equation t ht x).differentiableAt)
    (fun t ht x => (H.equation t ht x).deriv) hf ?_ H.initial
  intro t ht x
  exact hbound t ⟨hs.1.trans ht.1.le, ht.2.le⟩ x
end RicciFlow.Analysis.Heat.Evolving
