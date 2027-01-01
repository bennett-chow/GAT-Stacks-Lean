/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalEntropyDerivative
import RicciFlow.Analysis.Heat.Evolving.CanonicalLaplacianIntegrability
import RicciFlow.Analysis.Entropy.PerelmanSourceIdentity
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

/-! # Exact complete canonical Perelman pairing identity -/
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

/-- The complete canonical Perelman pairing satisfies the original exact
identity with the same heat-test mass and the actual mixed potential-gradient
term. Both displayed signed densities are genuinely integrable. -/
theorem canonical_complete_perelman_pairing_identity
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
    let μ := riemannianVolumeMeasure I M q
    let ψ := perelmanPotential (Module.finrank ℝ E) τ (u τ)
    Integrable (fun x => slicePerelmanV q (u τ) τ x * h τ x) μ ∧
    Integrable (fun x => u τ x * q.inner x (gradientFun q ψ x) (gradientFun q (h τ) x)) μ ∧
    backwardPerelmanPairing g b u h τ =
      τ * deriv (backwardEntropyPairing g b u h) τ + backwardEntropyPairing g b u h τ -
      (Module.finrank ℝ E : ℝ) / 2 * h 0 p -
      2 * τ * (∫ x, u τ x * q.inner x (gradientFun q ψ x) (gradientFun q (h τ) x) ∂μ) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let u := terminalDensity K p b
  let h := fun r => compactDataEvolution g K s f (b - r)
  let q := g (b - τ)
  let μ := riemannianVolumeMeasure I M q
  have hτT : τ ≤ b - a := by linarith [hτ.2, hs.1]
  have htime : b - τ ∈ Icc a b := ⟨by linarith [hτT], by linarith [hτ.1]⟩
  obtain ⟨hu, hp, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨_, hparts, _⟩ := canonical_complete_first_order_tails p g K hab hn hflow
    hcomplete hB hRm hDRm hKc hKd hτ.1 hτT
  obtain ⟨_, _, hΔ⟩ := canonical_complete_laplacian_integrable p g K hab hn hflow
    hcomplete hB hRm hDRm hKc hKd hτ.1 hτT
  obtain ⟨hh, hhA, _, hhG, hm⟩ := canonical_complete_backward_weight p g K hab hn
    hflow hcomplete hB hRm hKc hKd hs f hf hfc hfpos hA hfb
  let T := (τ + (b - s)) / 2
  have hT : T ∈ Ioo (0 : ℝ) (b - s) := by
    dsimp only [T]
    constructor <;> linarith [hτ.1, hτ.2]
  obtain ⟨G, hG, hgBound⟩ := hhG T hT
  have hτT' : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, by dsimp only [T]; linarith [hτ.2]⟩
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u τ) := hu.comp_contMDiff
    (f := fun x : M => (τ, x)) (contMDiff_const.prodMk contMDiff_id)
    (fun x => ⟨⟨hτ.1, hτT⟩, mem_univ x⟩)
  have hhs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (h τ) := hh.comp_contMDiff
    (f := fun x : M => (τ, x)) (contMDiff_const.prodMk contMDiff_id)
    (fun x => ⟨Ioo_subset_Ico_self hτ, mem_univ x⟩)
  have hRbound (x : M) : |metricScalarAt q x| ≤ (Module.finrank ℝ E : ℝ)^2 * B := by
    apply (RicciFlow.Geometry.Curvature.abs_scalar_le_curvDerivNorm q x).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [q, RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
      using hRm (b - τ) htime x
  have hRi : Integrable (fun x => metricScalarAt q x * u τ x) μ :=
    ((hparts τ ⟨le_rfl, hτT⟩).1).bdd_mul (metricScalar_smooth q).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hRbound x)
  have hmain := complete_perelman_source_identity q (hcomplete (b - τ) htime) p hA hG
    hus (hp τ ⟨hτ.1, hτT⟩) hhs hτ.1 (hhA τ (Ioo_subset_Icc_self hτ))
    (hgBound τ hτT') (hparts τ ⟨le_rfl, hτT⟩).1 (hparts τ ⟨le_rfl, hτT⟩).2.1
    (hparts τ ⟨le_rfl, hτT⟩).2.2.1 hRi (hΔ τ ⟨le_rfl, hτT⟩).1
    (hparts τ ⟨le_rfl, hτT⟩).2.2.2
  have hd := canonical_complete_entropy_hasDerivAt_source p g K hab hn hflow hcomplete hB
    hRm hDRm hKc hKd hs f hf hfc hfpos hA hfb hτ
  refine ⟨hmain.1, hmain.2.1, ?_⟩
  rw [hd.deriv]
  have hmτ := (hm τ (Ioo_subset_Ioc_self hτ)).2
  have hid := hmain.2.2
  dsimp only [q, u, h] at hid
  rw [hmτ] at hid
  exact hid

end RicciFlow.Analysis.Heat.Evolving
