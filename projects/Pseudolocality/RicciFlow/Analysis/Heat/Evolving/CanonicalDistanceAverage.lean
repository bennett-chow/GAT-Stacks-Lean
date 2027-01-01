/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalFirstMoment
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

/-- The actual distance average against the canonical complete kernel is
integrable and stays within one uniform additive constant of reference distance.
This gives distance comparison for a candidate exhaustion, without asserting
smoothness or a Hessian bound for the unbounded-data heat evolution. -/
theorem canonical_complete_distance_average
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
 :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
      Integrable (fun y => K x t y s * (riemannianEDistOf (g b) p y).toReal)
        (riemannianVolumeMeasure I M (g s)) ∧
      |(∫ y, K x t y s * (riemannianEDistOf (g b) p y).toReal
        ∂riemannianVolumeMeasure I M (g s)) - (riemannianEDistOf (g b) p x).toReal| ≤ D := by
  obtain ⟨D, hD, hmom⟩ := canonical_complete_uniform_first_moment p g K hab hn hflow
    hcomplete hB hRm hKc hKd
  obtain ⟨_, hpos, hmass, _⟩ := canonical_complete_heat_weight_laws p g K hab hn hflow
    hcomplete hB hRm hKc hKd
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g b).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨(g b).inner, (g b).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := (hcomplete b ⟨hab.le, le_rfl⟩).complete
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hEnorm : IsMetricNorm (I := I) (M := M) (g b) := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) (g b) x v
  have hdist (x y : M) : dist x y = (riemannianEDistOf (g b) x y).toReal := by
    rw [riemannianEDistOf_eq_riemannianEDist (I := I) (g b) hEnorm]
    exact HopfRinow.riemMetric_dist_eq (I := I) (M := M) x y
  refine ⟨D, hD, ?_⟩
  intro s t has hst htb x
  obtain ⟨hi, hb⟩ := hmom s t has hst htb x
  obtain ⟨hki, hkm⟩ := hmass s t has hst htb x
  have hdi : Integrable (fun y => K x t y s * dist x y)
      (riemannianVolumeMeasure I M (g s)) := by simpa only [hdist] using hi
  have hh := RicciFlow.Analysis.Integration.distance_average_integrable_and_close
    (riemannianVolumeMeasure I M (g s)) p x (hpos s t has hst htb x) hki hkm hdi
  simp only [hdist] at hh
  exact ⟨hh.1, hh.2.trans hb⟩

end RicciFlow.Analysis.Heat.Evolving
