/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompleteWeightedEntropy
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteFisher
import RicciFlow.Analysis.Parabolic.Fisher.MixedEnergy
import RicciFlow.Analysis.Entropy.BackwardPairings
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

/-- The actual compact-data heat weight has the exact terminal entropy limit. -/
theorem canonical_complete_heat_weighted_entropy_limit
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
    {s A : ℝ} (hs : s ∈ Ico a b) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfpos : ∀ x, 0 ≤ f x) (hA : 0 ≤ A) (hfb : ∀ x, f x ≤ A) :
    let u := terminalDensity K p b
    let h := fun r => compactDataEvolution g K s f (b - r)
    Tendsto (backwardEntropyPairing g b u h) (𝓝[>] 0)
      (𝓝 ((Module.finrank ℝ E : ℝ) / 2 * h 0 p)) := by
  obtain ⟨hsol, _, hb, _, _, _, _⟩ := canonical_complete_heat_weight p g K hab hn
    hflow hcomplete hB hRm hKc hKd hs f hf hfc hfpos hA hfb
  let h := fun r => compactDataEvolution g K s f (b - r)
  have hrev : Continuous (fun z : ℝ × M => (b - z.1, z.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hc : ContinuousOn (Function.uncurry h) (Icc 0 (b - s) ×ˢ univ) :=
    hsol.continuous.comp hrev.continuousOn (by
      intro z hz
      exact ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩)
  have hw (τ : ℝ) (hτ : τ ∈ Ioc 0 (b - s)) : Measurable (h τ) := by
    have hh : Continuous (h τ) := hc.comp_continuous
      (continuous_const.prodMk continuous_id) (fun x => ⟨⟨hτ.1.le, hτ.2⟩, mem_univ x⟩)
    exact hh.measurable
  have hbound : ∃ D ≥ 0, ∀ τ ∈ Ioc 0 (b - s), ∀ x, |h τ x| ≤ D := by
    refine ⟨A, hA, ?_⟩
    intro τ hτ x
    have hh := hb (b - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ x
    simpa only [h, abs_of_nonneg hh.1] using hh.2
  have hl : Tendsto (Function.uncurry h)
      (𝓝[Ioc 0 (b - s) ×ˢ (univ : Set M)] (0, p)) (𝓝 (h 0 p)) := by
    exact (hc.continuousWithinAt ⟨⟨le_rfl, (sub_pos.mpr hs.2).le⟩, mem_univ p⟩).mono
      (prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
  have hh := canonical_complete_weighted_entropy_limit p g K hn
    (hflow.mono hsub) (fun t ht => hcomplete t (hsub ht)) hB
    (fun t ht x => hRm t (hsub ht) x)
    (hKc.mono (kernelDomain_mono hs.1 le_rfl))
    (fun φ hφ hc r hsr hrb => hKd φ hφ hc r (hs.1.trans hsr) hrb)
    (show b ∈ Ioc s b from ⟨hs.2, le_rfl⟩) h (h 0 p) hw hbound hl
  rw [nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr hs.2)] at hh
  exact hh.2
end RicciFlow.Analysis.Heat.Evolving
