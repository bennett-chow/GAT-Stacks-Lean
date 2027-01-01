/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalPerelmanMonotonicity
import RicciFlow.Analysis.Heat.Evolving.CanonicalPerelmanContinuity
import RicciFlow.Analysis.Heat.Evolving.CanonicalEntropyEnergy
import RicciFlow.Analysis.Heat.Evolving.CanonicalEntropyC1
import RicciFlow.Analysis.Heat.Evolving.CanonicalMixedContinuity
import RicciFlow.Analysis.Heat.Evolving.CanonicalEntropyDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import RicciFlow.Analysis.Heat.Evolving.CanonicalBackwardWeight
import RicciFlow.Analysis.Heat.Evolving.CanonicalEntropyGradient
import RicciFlow.Analysis.Heat.Evolving.CanonicalWeightedEntropySource
import RicciFlow.Analysis.Entropy.CompleteRicciPairing
import RicciFlow.Analysis.Entropy.BackwardPairings
import RicciFlow.Analysis.Heat.Evolving.CanonicalEntropySource
import RicciFlow.Analysis.Integration.MovingDominatedContinuity
import RicciFlow.Analysis.Heat.Evolving.CanonicalSquaredEntropy
import RicciFlow.Analysis.Heat.Evolving.CanonicalFirstOrderTails
import RicciFlow.Analysis.Entropy.EntropyGradientControl
import RicciFlow.Analysis.Integration.Integral.UniformTwoMajorantTails
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteDensity
import RicciFlow.Analysis.Heat.Evolving.CanonicalFirstOrderGaussian
import RicciFlow.Analysis.Heat.Evolving.TerminalFirstOrderControl
import RicciFlow.Analysis.Integration.MovingGaussianWindowTails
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

/-! # Continuity of the complete Perelman pairing -/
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
open Pseudolocality RicciFlow.Analysis.Entropy DifferentialGeometry.PDE.RicciFlow.Entropy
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

/-- The original complete weighted-identity contract for the same canonical
kernel and actual compact-data heat weight: C1 entropy, the original energy
derivative, the exact mixed-term identity, continuity and monotonicity. All
integrals in the identities are genuinely integrable in the same slice volume. -/
theorem canonical_complete_weighted_identities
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
    {s A : ℝ} (hs : s ∈ Ico a b) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfpos : ∀ x, 0 ≤ f x) (hA : 0 ≤ A) (hfb : ∀ x, f x ≤ A) :
    let u := terminalDensity K p b
    let h := fun r => compactDataEvolution g K s f (b - r)
    let F := backwardEntropyPairing g b u h
    let V := backwardPerelmanPairing g b u h
    let mass := h 0 p
    ContDiffOn ℝ 1 F (Ioo 0 (b - s)) ∧
    (∀ τ ∈ Ioo 0 (b - s),
      let q := g (b - τ)
      let ψ := perelmanPotential (Module.finrank ℝ E) τ (u τ)
      let energy := fun x => (q.inner x (gradientFun q ψ x) (gradientFun q ψ x) +
        metricScalarAt q x) * u τ x * h τ x
      Integrable energy (riemannianVolumeMeasure I M q) ∧
      HasDerivAt F ((∫ x, energy x ∂riemannianVolumeMeasure I M q) -
        (Module.finrank ℝ E : ℝ) / (2 * τ) * mass) τ) ∧
    (∀ τ ∈ Ioo 0 (b - s),
      let q := g (b - τ)
      let μ := riemannianVolumeMeasure I M q
      let ψ := perelmanPotential (Module.finrank ℝ E) τ (u τ)
      let mixed := fun x => u τ x * q.inner x (gradientFun q ψ x) (gradientFun q (h τ) x)
      Integrable (fun x => slicePerelmanV q (u τ) τ x * h τ x) μ ∧ Integrable mixed μ ∧
      V τ = τ * deriv F τ + F τ - (Module.finrank ℝ E : ℝ) / 2 * mass -
        2 * τ * (∫ x, mixed x ∂μ)) ∧
    ContinuousOn V (Ioo 0 (b - s)) ∧ AntitoneOn V (Ioo 0 (b - s)) := by
  exact ⟨canonical_complete_entropy_contDiffOn p g K hab hn hflow hcomplete hB hRm hDRm
      hKc hKd hs f hf hfc hfpos hA hfb,
    fun τ hτ => canonical_complete_entropy_hasDerivAt_energy p g K hab hn hflow hcomplete
      hB hRm hDRm hKc hKd hs f hf hfc hfpos hA hfb hτ,
    fun τ hτ => canonical_complete_perelman_pairing_identity p g K hab hn hflow hcomplete
      hB hRm hDRm hKc hKd hs f hf hfc hfpos hA hfb hτ,
    canonical_complete_perelman_pairing_continuousOn p g K hab hn hflow hcomplete hB hRm hDRm
      hKc hKd hs f hf hfc hfpos hA hfb,
    canonical_complete_perelman_pairing_antitoneOn p g K hab hn hflow hcomplete hB hRm hDRm
      hKc hKd hs f hf hfc hfpos hA hfb⟩

end RicciFlow.Analysis.Heat.Evolving
