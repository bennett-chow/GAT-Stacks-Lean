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

/-- The actual scaled mixed term tends to zero; no finite unscaled mixed limit is assumed. -/
theorem canonical_complete_scaled_mixed_limit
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
    Tendsto (fun τ => 2 * τ * (∫ x, u τ x * (g (b - τ)).inner x
      (gradientFun (g (b - τ)) (perelmanPotential (Module.finrank ℝ E) τ (u τ)) x)
      (gradientFun (g (b - τ)) (h τ) x)
      ∂riemannianVolumeMeasure I M (g (b - τ)))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hu, hp, _, hm, _, _, _⟩ := canonical_complete_density_inputs p g K hab hn
    hflow hcomplete hB hRm hKc hKd
  obtain ⟨hI, C, τ₀, hC, hτ₀, hτ₀L, hIb⟩ := canonical_complete_fisher_information p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd
  obtain ⟨_, _, _, hg, _⟩ := canonical_complete_backward_weight p g K hab hn hflow hcomplete
    hB hRm hKc hKd hs f hf hfc hfpos hA hfb
  let u := terminalDensity K p b
  let h := fun r => compactDataEvolution g K s f (b - r)
  let η := (b - s) / 2
  have hη : η ∈ Ioo 0 (b - s) := ⟨by dsimp [η]; linarith [hs.2], by dsimp [η]; linarith [hs.2]⟩
  obtain ⟨G, hG, hgb⟩ := hg η hη
  let L := min τ₀ η
  have hL : 0 < L := lt_min hτ₀ hη.1
  have hbnd (τ : ℝ) (hτ : τ ∈ Ioc 0 L) :
      |2 * τ * (∫ x, u τ x * (g (b - τ)).inner x
        (gradientFun (g (b - τ)) (perelmanPotential (Module.finrank ℝ E) τ (u τ)) x)
        (gradientFun (g (b - τ)) (h τ) x)
        ∂riemannianVolumeMeasure I M (g (b - τ)))| ≤
          (2 * G * Real.sqrt C) * Real.sqrt τ := by
    have ht₀ : τ ∈ Ioc 0 τ₀ := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
    have htη : τ ∈ Icc 0 η := ⟨hτ.1.le, hτ.2.trans (min_le_right _ _)⟩
    have htL : τ ∈ Ioc 0 (b - a) := ⟨hτ.1, ht₀.2.trans hτ₀L⟩
    let q := g (b - τ)
    let μ := riemannianVolumeMeasure I M q
    let e := fun x => q.inner x (gradientFun q (h τ) x) (gradientFun q (h τ) x)
    have hepos (x : M) : 0 ≤ e x := metric_inner_self_nonneg q x _
    have he : Integrable (fun x => u τ x * e x) μ :=
      (hm τ htL).1.mul_bdd (measurable_inner_gradientFun q (h τ) (h τ)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (hepos x)] using hgb τ htη x)
    have heb : (∫ x, u τ x * e x ∂μ) ≤ G ^ 2 := by
      calc
        _ ≤ ∫ x, u τ x * G ^ 2 ∂μ := integral_mono he ((hm τ htL).1.mul_const _) (fun x =>
          mul_le_mul_of_nonneg_left (hgb τ htη x) (hp τ htL x).le)
        _ = G ^ 2 := by rw [integral_mul_const, (hm τ htL).2, one_mul]
    exact mixed_entropy_gradient_coarse_bound q μ (Module.finrank ℝ E)
      (hu.comp_contMDiff (f := fun x : M => (τ, x))
        (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨htL, mem_univ x⟩))
      (hp τ htL) hτ.1 hC.le hG (h τ) (hI τ htL) he (hIb τ ht₀) heb
  have hh := tendsto_zero_of_sqrt_time_bound hbnd
  rwa [nhdsWithin_Ioc_eq_nhdsGT hL] at hh
end RicciFlow.Analysis.Heat.Evolving
