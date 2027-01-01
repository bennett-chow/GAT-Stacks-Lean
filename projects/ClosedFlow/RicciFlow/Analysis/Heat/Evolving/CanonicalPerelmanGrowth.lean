/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalPerelmanUpper
import RicciFlow.Analysis.Integration.GaussianUpperDecay
import RicciFlow.Analysis.Integration.ActualUniformGaussianMajorant
import RicciFlow.Analysis.Heat.Evolving.CanonicalFirstOrderGaussian
import RicciFlow.Analysis.Heat.Evolving.TerminalPerelmanUpper
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteLaplacian
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteDensity
import RicciFlow.Analysis.Heat.Evolving.CanonicalScalarGaussian
import RicciFlow.Analysis.Heat.Evolving.TerminalFirstOrderGaussian
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteEntropy
import RicciFlow.Analysis.Parabolic.Fisher.ConjugateEntropy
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

/-! # One-sided Gaussian bound for the actual complete Perelman density -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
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
open Pseudolocality
universe v
variable {E H : Type*} {M : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {a b B B₁ : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- The same complete canonical Perelman density is bounded above on a
positive window, and its positive part vanishes uniformly outside growing
reference-distance levels. -/
theorem canonical_complete_perelman_upper_bounded_and_decay
    (p : M) (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B)
    (hDRm : ∀ t ∈ Icc a b, ∀ x : M,
      DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 1 (g t) x ≤ B₁)
    (hKc : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hKd : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∀ s, a ≤ s → s ≤ b →
        IsHeatSolution g s b f (compactDataEvolution g K s f) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K s f t x| ≤ D)
    {δ : ℝ} (hδ : 0 < δ) (hδT : δ ≤ b - a) :
    (∃ A : ℝ, ∀ τ ∈ Icc δ (b - a), ∀ x,
      RicciFlow.Analysis.Entropy.slicePerelmanV (g (b - τ))
        (terminalDensity K p b τ) τ x ≤ A) ∧
    ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ τ ∈ Icc δ (b - a), ∀ x,
      R ≤ (riemannianEDistOf (g b) p x).toReal →
      RicciFlow.Analysis.Entropy.slicePerelmanV (g (b - τ))
        (terminalDensity K p b τ) τ x ≤ ε := by
  obtain ⟨C, c, hC, hc, hb⟩ := canonical_complete_perelman_upper_gaussian p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  have henv (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) (x : M) :
      RicciFlow.Analysis.Entropy.slicePerelmanV (g (b - τ)) (terminalDensity K p b τ) τ x ≤
        (C * δ ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          Real.exp (-(riemannianEDistOf (g b) p x).toReal ^ 2 / (c * (b - a))) :=
    (hb τ hτ x).trans (RicciFlow.Analysis.Integration.gaussian_time_window_bound
      (Module.finrank ℝ E) hC.le hc hδ hτ.1 hτ.2)
  have hh := RicciFlow.Analysis.Integration.gaussian_upper_bounded_and_decay
    (fun τ => RicciFlow.Analysis.Entropy.slicePerelmanV (g (b - τ))
      (terminalDensity K p b τ) τ) (fun x => (riemannianEDistOf (g b) p x).toReal)
    (Icc δ (b - a)) (by positivity : 0 ≤ C * δ ^ (-(Module.finrank ℝ E : ℝ) / 2))
    (by positivity : 0 < c * (b - a)) henv
  exact ⟨⟨_, hh.1⟩, hh.2⟩

end RicciFlow.Analysis.Heat.Evolving
