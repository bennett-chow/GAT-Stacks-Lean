/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalEntropyDerivative
import RicciFlow.Analysis.Entropy.EntropySourceIntegral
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

/-! # Original energy form of the complete entropy derivative -/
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

/-- The complete entropy derivative has exactly the original energy form,
with the mass equal to the same heat weight evaluated at the terminal pole. -/
theorem canonical_complete_entropy_hasDerivAt_energy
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
    (hfpos : ∀ x, 0 ≤ f x) (hA : 0 ≤ A) (hfb : ∀ x, f x ≤ A)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (b - s)) :
    let u := terminalDensity K p b
    let h := fun r => compactDataEvolution g K s f (b - r)
    let q := g (b - τ)
    let ψ := perelmanPotential (Module.finrank ℝ E) τ (u τ)
    let energy := fun x => (q.inner x (gradientFun q ψ x) (gradientFun q ψ x) +
      metricScalarAt q x) * u τ x * h τ x
    Integrable energy (riemannianVolumeMeasure I M q) ∧
    HasDerivAt (backwardEntropyPairing g b u h)
      ((∫ x, energy x ∂riemannianVolumeMeasure I M q) -
        (Module.finrank ℝ E : ℝ) / (2 * τ) * h 0 p) τ := by
  let u := terminalDensity K p b
  let h := fun r => compactDataEvolution g K s f (b - r)
  have hτT : τ ≤ b - a := by linarith [hτ.2, hs.1]
  obtain ⟨hu, hp, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨hh, hhA, _, _, hm⟩ := canonical_complete_backward_weight p g K hab hn
    hflow hcomplete hB hRm hKc hKd hs f hf hfc hfpos hA hfb
  have hJ : ({τ} : Set ℝ) ⊆ Icc τ (b - a) := by
    intro r hr
    simpa only [mem_singleton_iff.mp hr] using (show τ ∈ Icc τ (b - a) from ⟨le_rfl, hτT⟩)
  have hJI : ({τ} : Set ℝ) ⊆ Ico (0 : ℝ) (b - s) := by
    intro r hr
    simpa only [mem_singleton_iff.mp hr] using Ioo_subset_Ico_self hτ
  have hhJ : ContinuousOn (Function.uncurry h) (({τ} : Set ℝ) ×ˢ univ) :=
    hh.continuousOn.mono (prod_mono hJI Subset.rfl)
  have hhAJ : ∀ r ∈ ({τ} : Set ℝ), ∀ x, |h r x| ≤ A := fun r hr =>
    hhA r (Ico_subset_Icc_self (hJI hr))
  have hSi := (canonical_complete_weighted_entropy_source p g K hab hn hflow hcomplete hB
    hRm hDRm hKc hKd hτ.1 hτT hA hJ h hhJ hhAJ).1 τ (mem_singleton τ)
  have hMi := hm τ (Ioo_subset_Ioc_self hτ)
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u τ) := hu.comp_contMDiff
    (f := fun x : M => (τ, x)) (contMDiff_const.prodMk contMDiff_id)
    (fun x => ⟨⟨hτ.1, hτT⟩, mem_univ x⟩)
  have hid := integral_entropy_source_eq_energy (g (b - τ)) hus
    (hp τ ⟨hτ.1, hτT⟩) hτ.1 hSi hMi.1
  have heq := hid.2
  rw [hMi.2] at heq
  have hd := canonical_complete_entropy_hasDerivAt_source p g K hab hn hflow hcomplete hB
    hRm hDRm hKc hKd hs f hf hfc hfpos hA hfb hτ
  exact ⟨hid.1, hd.congr_deriv heq⟩

end RicciFlow.Analysis.Heat.Evolving
