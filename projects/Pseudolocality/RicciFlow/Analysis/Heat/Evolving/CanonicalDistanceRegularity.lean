/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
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

/-! # Uniform one-volume bounds for the canonical complete kernel -/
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

/-- The actual unbounded reference-distance average is a smooth heat
solution at positive times. Compact truncations, local value bounds and the
actual first moments supply regularity; no unbounded-data heat law is assumed. -/
theorem canonical_complete_distance_heat_regularity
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
        ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K s f t x| ≤ D)
    {s : ℝ} (has : a ≤ s) :
    let F := fun y => (riemannianEDistOf (g b) p y).toReal
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (compactDataEvolution g K s F)) (Ioc s b ×ˢ univ) ∧
      ∀ t ∈ Ioo s b, ∀ x, HasDerivAt (fun r => compactDataEvolution g K s F r x)
        (laplacian (LeviCivita (g t)) (g t) (compactDataEvolution g K s F t) x) t := by
  let F := fun y => (riemannianEDistOf (g b) p y).toReal
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top (g b) p x)).comp
      (continuous_riemannianEDist (g b) p).continuousAt
  have hF0 (x : M) : 0 ≤ F x := ENNReal.toReal_nonneg
  obtain ⟨hK, hforward⟩ := canonical_complete_forward_laws p g K hab hn hflow hcomplete
    hB hRm hKc hKd
  obtain ⟨_, hpos, _, _⟩ := canonical_complete_heat_weight_laws p g K hab hn hflow
    hcomplete hB hRm hKc hKd
  obtain ⟨D, hD, havg⟩ := canonical_complete_distance_average p g K hab hn hflow
    hcomplete hB hRm hKc hKd
  have hi (t : ℝ) (ht : t ∈ Ioc s b) (x : M) :
      Integrable (fun y => K x t y s * F y) (riemannianVolumeMeasure I M (g s)) :=
    (havg s t has ht.1 ht.2 x).1
  have hlocal (Q : Set M) (hQ : IsCompact Q) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Ioc s b, ∀ x ∈ Q, compactDataEvolution g K s F t x ≤ C := by
    obtain ⟨C, hC⟩ := (hQ.image hF).bddAbove
    refine ⟨max 0 C + D, add_nonneg (le_max_left _ _) hD, ?_⟩
    intro t ht x hx
    have hxC : F x ≤ C := hC ⟨x, hx, rfl⟩
    have hh := (abs_le.mp (havg s t has ht.1 ht.2 x).2).2
    rw [compactDataEvolution, ite_eq_right (ne_of_gt ht.1)]
    change (∫ y, K x t y s * F y ∂riemannianVolumeMeasure I M (g s)) ≤ _
    change (∫ y, K x t y s * F y ∂riemannianVolumeMeasure I M (g s)) - F x ≤ D at hh
    linarith [le_max_right (0 : ℝ) C]
  have hfw := fun t (ht : t ∈ Ioo s b) => hforward s t has ht.1 ht.2.le
  have hp := fun t (ht : t ∈ Ioc s b) => hpos s t has ht.1 ht.2
  exact ⟨contMDiffOn_weightedDataEvolution_positive hK hfw hflow.metric_local_extension has
    hp hF hF0 hi hlocal,
    fun t ht x => hasDerivAt_weightedDataEvolution hK hfw hflow.metric_local_extension has
      hp hF hF0 hi hlocal ht x⟩

end RicciFlow.Analysis.Heat.Evolving
