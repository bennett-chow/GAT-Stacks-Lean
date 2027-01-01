/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteDensity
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

/-! # Complete entropy for the kernel determined by actual heat evolution -/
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

/-- The same canonical complete kernel has finite Fisher information at every
positive backward time and a uniform C/tau bound near its pole. The amplitude,
entropy and Hamilton estimates are all produced from actual geometry. -/
theorem canonical_complete_fisher_information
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
 :
    let u := terminalDensity K p b
    (∀ τ ∈ Ioc 0 (b - a), Integrable (fun x =>
      (g (b - τ)).inner x (gradientFun (g (b - τ)) (u τ) x)
        (gradientFun (g (b - τ)) (u τ) x) / u τ x)
      (riemannianVolumeMeasure I M (g (b - τ)))) ∧
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ ≤ b - a ∧ ∀ τ ∈ Ioc 0 τ₀,
      (∫ x, (g (b - τ)).inner x (gradientFun (g (b - τ)) (u τ) x)
        (gradientFun (g (b - τ)) (u τ) x) / u τ x
        ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ C / τ := by
  obtain ⟨hu, hp, heq, hm, P, hP, hamp⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  have hf := canonical_complete_terminal_weighted_entropy p g K hab hn hflow
    hcomplete hB hRm hKc hKd (fun _ _ => 1) 1
    (fun _ _ => measurable_const) ⟨1, by norm_num, fun _ _ _ => by norm_num⟩ tendsto_const_nhds
  apply coarse_fisher_of_conjugate_entropy g hab hn hB hP hflow hcomplete
    (fun t ht x => by
      simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
        using hRm t ht x) hDRm (terminalDensity K p b) hu hp hamp heq
    (fun τ hτ => (hm τ hτ).1) (fun τ hτ => (hm τ hτ).2)
  · intro τ hτ
    simpa only [mul_one, terminalPotential] using hf.1 τ hτ
  · simpa only [mul_one, terminalPotential] using hf.2

end RicciFlow.Analysis.Heat.Evolving
