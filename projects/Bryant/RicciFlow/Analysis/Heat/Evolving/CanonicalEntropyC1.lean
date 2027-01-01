/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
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

/-! # Continuous differentiability of the complete entropy pairing -/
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

/-- The actual complete entropy-source integral is continuous on the full
open interval between the pole and the initial heat test. -/
theorem canonical_complete_entropy_source_integral_continuousOn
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
 :
    let u := terminalDensity K p b
    let h := fun r => compactDataEvolution g K s f (b - r)
    ContinuousOn (fun τ => ∫ x, sliceEntropySource (g (b - τ)) (u τ) τ x * h τ x
      ∂riemannianVolumeMeasure I M (g (b - τ))) (Ioo 0 (b - s)) := by
  dsimp only
  let h := fun r => compactDataEvolution g K s f (b - r)
  obtain ⟨hh, hhA, _⟩ := canonical_complete_backward_weight p g K hab hn
    hflow hcomplete hB hRm hKc hKd hs f hf hfc hfpos hA hfb
  intro τ hτ
  let δ := τ / 2
  let T := (τ + (b - s)) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith [hτ.1]
  have hT : T ∈ Ioo (0 : ℝ) (b - s) := by
    dsimp only [T]
    constructor <;> linarith [hτ.1, hτ.2]
  have hτJ : τ ∈ Ioo δ T := by
    dsimp only [δ, T]
    constructor <;> linarith [hτ.1, hτ.2]
  have hJI : Ioo δ T ⊆ Ioo (0 : ℝ) (b - s) := fun r hr =>
    ⟨hδ.trans hr.1, hr.2.trans hT.2⟩
  have hJ : Ioo δ T ⊆ Icc δ (b - a) := fun r hr =>
    ⟨hr.1.le, by linarith [hr.2, hT.2, hs.1]⟩
  have hδT : δ ≤ b - a := (hJ hτJ).1.trans (hJ hτJ).2
  have hhJ : ContinuousOn (Function.uncurry h) (Ioo δ T ×ˢ univ) :=
    hh.continuousOn.mono (prod_mono (hJI.trans Ioo_subset_Ico_self) Subset.rfl)
  have hhAJ : ∀ r ∈ Ioo δ T, ∀ x, |h r x| ≤ A := fun r hr =>
    hhA r (Ioo_subset_Icc_self (hJI hr))
  have hc := (canonical_complete_weighted_entropy_source p g K hab hn hflow hcomplete hB
    hRm hDRm hKc hKd hδ hδT hA hJ h hhJ hhAJ).2.1
  exact ((hc τ hτJ).continuousAt (isOpen_Ioo.mem_nhds hτJ)).continuousWithinAt

/-- The complete canonical entropy pairing is genuinely C1 on the entire
positive open backward interval, with the actual moving volume. -/
theorem canonical_complete_entropy_contDiffOn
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
 :
    let u := terminalDensity K p b
    let h := fun r => compactDataEvolution g K s f (b - r)
    ContDiffOn ℝ 1 (backwardEntropyPairing g b u h) (Ioo 0 (b - s)) := by
  let u := terminalDensity K p b
  let h := fun r => compactDataEvolution g K s f (b - r)
  have hd := fun τ hτ => canonical_complete_entropy_hasDerivAt_source p g K hab hn hflow
    hcomplete hB hRm hDRm hKc hKd hs f hf hfc hfpos hA hfb (τ := τ) hτ
  have hc := canonical_complete_entropy_source_integral_continuousOn p g K hab hn hflow
    hcomplete hB hRm hDRm hKc hKd hs f hf hfc hfpos hA hfb
  apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
  refine ⟨fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt, ?_⟩
  apply hc.congr
  intro τ hτ
  exact (hd τ hτ).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hτ)

end RicciFlow.Analysis.Heat.Evolving
