/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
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

/-! # Canonical weighted entropy source integrability and continuity -/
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
open Pseudolocality RicciFlow.Analysis.Entropy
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

/-- Bounded jointly continuous weights preserve the canonical entropy-source
integrability, uniform tails and continuity of its moving-volume integral on any
positive-time window. The weight may be signed and need not be a heat solution. -/
theorem canonical_complete_weighted_entropy_source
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
    {δ A : ℝ} (hδ : 0 < δ) (hδT : δ ≤ b - a) (hA : 0 ≤ A)
    {J : Set ℝ} (hJ : J ⊆ Icc δ (b - a)) (h : ℝ → M → ℝ)
    (hh : ContinuousOn (Function.uncurry h) (J ×ˢ univ))
    (hhA : ∀ τ ∈ J, ∀ x, |h τ x| ≤ A) :
    let F := fun τ x => sliceEntropySource (g (b - τ)) (terminalDensity K p b τ) τ x * h τ x
    (∀ τ ∈ J, Integrable (F τ) (riemannianVolumeMeasure I M (g (b - τ)))) ∧
    ContinuousOn (fun τ => ∫ x, F τ x ∂riemannianVolumeMeasure I M (g (b - τ))) J ∧
    ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ τ ∈ J,
      (∫ x in (riemannianClosedBallOf (g b) p R)ᶜ, |F τ x|
        ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ ε := by
  let F := fun τ x => sliceEntropySource (g (b - τ)) (terminalDensity K p b τ) τ x * h τ x
  let μ := fun τ => riemannianVolumeMeasure I M (g (b - τ))
  obtain ⟨hS, C, hC, hSC⟩ := canonical_complete_entropy_source_control p g K hab hn hflow
    hcomplete hB hRm hKc hKd hδ
  obtain ⟨W, hW0, hWi, hWbound, hWB⟩ := canonical_complete_first_order_majorant p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨hDi, _, hDT⟩ := canonical_complete_first_order_tails p g K hab hn hflow hcomplete
    hB hRm hDRm hKc hKd hδ hδT
  have hJI : J ⊆ Ioc (0 : ℝ) (b - a) := fun τ hτ =>
    ⟨hδ.trans_le (hJ hτ).1, (hJ hτ).2⟩
  have hFc : ContinuousOn (Function.uncurry F) (J ×ˢ univ) :=
    (hS.continuousOn.mono (prod_mono hJI Subset.rfl)).mul hh
  let D := C * (A + 1)
  have hD : 0 < D := mul_pos hC (by linarith only [hA])
  have hb (τ : ℝ) (hτ : τ ∈ J) (x : M) :
      |F τ x| ≤ D * terminalFirstOrderControl g K p b τ x := by
    dsimp only [F]
    rw [abs_mul]
    have hposD : 0 ≤ C * terminalFirstOrderControl g K p b τ x :=
      (abs_nonneg _).trans (hSC τ (hJ hτ) x)
    have hb := mul_le_mul (hSC τ (hJ hτ) x) (hhA τ hτ x) (abs_nonneg _) hposD
    exact hb.trans ((mul_le_mul_of_nonneg_left (by linarith : A ≤ A + 1) hposD).trans_eq
      (by dsimp only [D]; ring))
  have hFi (τ : ℝ) (hτ : τ ∈ J) : Integrable (F τ) (μ τ) := by
    have hslice : Continuous (F τ) := hFc.comp_continuous (f := fun x : M => (τ, x))
      (continuous_const.prodMk continuous_id) (fun x => ⟨hτ, mem_univ x⟩)
    apply ((hDi τ (hJ hτ)).const_mul D).mono' hslice.aestronglyMeasurable
    exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb τ hτ x
  refine ⟨hFi, ?_, ?_⟩
  · have hgreg := (reversed_ricci_flow_locally_smooth g hflow).mono
      (hJI.trans Ioc_subset_Icc_self)
    apply RicciFlow.Analysis.Integration.continuousOn_moving_integral_of_majorant
      (g b) (fun τ => g (b - τ))
      (fun α i j => (chartGramMatrix_joint_contMDiffOn (fun τ => g (b - τ)) J
        hgreg.contMDiffOn α i j).continuousOn)
      F hFc (hWi.const_mul D)
    intro τ hτ x
    have hρ := (riemannianVolumeDensity_pos (g b) (g (b - τ)) x).le
    have h₁ := mul_le_mul_of_nonneg_left (hb τ hτ x) hρ
    have h₂ := mul_le_mul_of_nonneg_left (hWbound τ (hJ hτ) x) hD.le
    change _ ≤ D * W x
    nlinarith only [h₁, h₂]
  · intro ε hε
    obtain ⟨R₀, hR₀, hR⟩ := hDT (ε / D) (div_pos hε hD)
    refine ⟨R₀, hR₀, ?_⟩
    intro R hR' τ hτ
    have hm := integral_mono_ae (μ := (μ τ).restrict (riemannianClosedBallOf (g b) p R)ᶜ)
      (hFi τ hτ).abs.integrableOn ((hDi τ (hJ hτ)).const_mul D).integrableOn
      (Eventually.of_forall (hb τ hτ))
    change (∫ x in (riemannianClosedBallOf (g b) p R)ᶜ, |F τ x| ∂μ τ) ≤ _
    rw [integral_const_mul] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_left (hR R hR' τ (hJ hτ)) hD.le).trans_eq
      (mul_div_cancel₀ ε hD.ne'))

end RicciFlow.Analysis.Heat.Evolving
