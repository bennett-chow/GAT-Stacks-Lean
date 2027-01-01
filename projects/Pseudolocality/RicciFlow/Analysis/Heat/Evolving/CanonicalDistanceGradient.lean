/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.DistanceHeatGradient
import RicciFlow.Analysis.Heat.Evolving.CanonicalDistanceRegularity
import RicciFlow.Analysis.Heat.Evolving.CanonicalDistanceAverage
import RicciFlow.Analysis.Heat.Evolving.CanonicalForwardLaws
import RicciFlow.Analysis.Heat.Evolving.WeightedDataRegularity
import RicciFlow.Analysis.Heat.Evolving.CanonicalHeatWeightLaws
import RicciFlow.Analysis.Integration.DistanceAverage
import RicciFlow.Analysis.Integration.MovingGaussianFirstMoment
import RicciFlow.Geometry.Flow.RicciFlow.HamiltonGeometry
import RicciFlow.Geometry.Flow.RicciFlow.KernelDensity
import RicciFlow.Analysis.Heat.Evolving.TerminalDensityConsumer
import RicciFlow.Analysis.Heat.Evolving.CompleteMovingEntropy
import RicciFlow.Analysis.Heat.Evolving.CompleteMovingIntegrability
import RicciFlow.Analysis.Heat.Evolving.CompleteEntropyGeometry
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.RetainedGaussianEstimates
import RicciFlow.Analysis.Heat.Evolving.GeometricCoresFromRicciFlow
import RicciFlow.Analysis.Heat.Evolving.GeometricCoreBalls
import RicciFlow.Analysis.Heat.Evolving.CompleteLeadingGaussian

/-! # Uniform gradient of the canonical distance heat evolution -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Analysis.Parabolic
open RicciFlow.Geometry.Flow
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff NNReal Topology
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
open Pseudolocality
universe v
variable {E H : Type*} {M : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {a b B : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- The same canonical unbounded distance average has a uniform actual
gradient bound on the final slice, produced by signed local energy. -/
theorem canonical_complete_distance_heat_gradient
    (p : M) (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B)
    (hKc : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hKd : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∀ s, a ≤ s → s ≤ b →
        IsHeatSolution g s b f (compactDataEvolution g K s f) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K s f t x| ≤ D) :
    let F := fun y => (riemannianEDistOf (g b) p y).toReal
    ∃ C : ℝ, 0 < C ∧ ∀ x,
      (g b).inner x (gradientFun (g b) (compactDataEvolution g K a F b) x)
        (gradientFun (g b) (compactDataEvolution g K a F b) x) ≤ C := by
  let F := fun y => (riemannianEDistOf (g b) p y).toReal
  obtain ⟨hreg, heq⟩ := canonical_complete_distance_heat_regularity p g K hab hn hflow
    hcomplete hB hRm hKc hKd le_rfl
  obtain ⟨D, hD, havg⟩ := canonical_complete_distance_average p g K hab hn hflow
    hcomplete hB hRm hKc hKd
  apply distance_controlled_heat_gradient_bound p g hab hn hflow
    (hcomplete b ⟨hab.le, le_rfl⟩) hB hRm (compactDataEvolution g K a F) hreg heq hD
  intro t ht x
  rw [compactDataEvolution, ite_eq_right (ne_of_gt ht.1)]
  exact (havg a t le_rfl ht.1 ht.2 x).2

end RicciFlow.Analysis.Heat.Evolving
