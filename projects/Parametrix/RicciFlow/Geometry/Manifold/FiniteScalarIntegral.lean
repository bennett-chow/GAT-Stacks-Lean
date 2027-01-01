/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteScalarObservation
import RicciFlow.Analysis.Manifold.ChartJetIntegral

/-!
# Spatial differentiation of actual intrinsic finite scalar integrals

A continuous family in the original intrinsic Cm norm has actual spatial
derivatives commuting with the pointwise integral on every compact chart core.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold ChartedSpace MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace FiniteCovariantComponents
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- On a neighborhood of any original compact coordinate core, actual
spatial derivatives commute with the integral of a continuous intrinsic
Cm family. The finite spatial derivatives are integrable conclusions. -/
theorem intrinsicScalarIntegral_chart_jets (g : SmoothRiemannianMetric I M)
    (A : CompactPreferredChartCore I M) (m : ℕ) (μ : Measure P) [IsFiniteMeasure μ]
    (f : P → IntrinsicScalarSpace g m) (hf : Continuous f) :
    ∃ U : Set E, IsOpen U ∧ A.carrier ⊆ U ∧ U ⊆ (extChartAt I A.center).target ∧
      ContDiffOn ℝ m (fun x => ∫ p, f p ((extChartAt I A.center).symm x) ∂μ) U ∧
      ∀ q ≤ m, ∀ x ∈ U,
        Integrable (fun p => iteratedFDeriv ℝ q
          (fun y => f p ((extChartAt I A.center).symm y)) x) μ ∧
        iteratedFDeriv ℝ q (fun y => ∫ p, f p ((extChartAt I A.center).symm y) ∂μ) x =
          ∫ p, iteratedFDeriv ℝ q (fun y => f p ((extChartAt I A.center).symm y)) x ∂μ := by
  obtain ⟨ι, K, hc⟩ := exists_finite_preferred_core_cover (I := I) (M := M)
  have hobs := (finiteObservationCLM g m K hc).continuous.comp hf
  exact integral_chart_regular_and_jets_of_observation K hc A m μ (fun p => f p)
    (fun p => IntrinsicScalarSpace.contMDiff g m (f p)) hobs

end FiniteCovariantComponents
