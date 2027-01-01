/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalLaplacianIntegrability
import RicciFlow.Analysis.Heat.Evolving.TerminalPerelmanControl
import RicciFlow.Analysis.Entropy.SlicePerelmanSmooth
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

/-! # Absolute canonical Perelman density integrability and tails -/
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

/-- The actual Perelman density of the same canonical complete kernel is
absolutely integrable with one L1 bound and uniformly vanishing spatial tails
on every positive-time window, independently of any heat-weight start time. -/
theorem canonical_complete_perelman_integrable_and_tails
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
    (∃ C > (0 : ℝ), ∀ τ ∈ Icc δ (b - a),
      let v := slicePerelmanV (g (b - τ)) (terminalDensity K p b τ) τ
      let μ := riemannianVolumeMeasure I M (g (b - τ))
      Integrable v μ ∧ (∫ x, |v x| ∂μ) ≤ C) ∧
    ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ τ ∈ Icc δ (b - a),
      (∫ x in (riemannianClosedBallOf (g b) p R)ᶜ,
        |slicePerelmanV (g (b - τ)) (terminalDensity K p b τ) τ x|
        ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ ε := by
  obtain ⟨hu, hp, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨hFi, _, hFT⟩ := canonical_complete_first_order_tails p g K hab hn hflow
    hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨W, hW0, _, _, hWB⟩ := canonical_complete_first_order_majorant p g K hab hn hflow
    hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨CL, hCL, hLi⟩ := canonical_complete_laplacian_integrable p g K hab hn hflow
    hcomplete hB hRm hDRm hKc hKd hδ hδT
  have hLT := canonical_complete_laplacian_tails p g K hab hn hflow hcomplete
    hB hRm hDRm hKc hKd hδ hδT
  let V := fun τ => slicePerelmanV (g (b - τ)) (terminalDensity K p b τ) τ
  let L := fun τ x => |laplacian (LeviCivita (g (b - τ))) (g (b - τ))
    (terminalDensity K p b τ) x|
  let R := (Module.finrank ℝ E : ℝ) ^ 2 * B
  let A := (b - a) * (1 + R) + 1 + (Module.finrank ℝ E : ℝ)
  have hR0 : 0 ≤ R := mul_nonneg (sq_nonneg _) hB
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hT : 0 < b - a := sub_pos.mpr hab
  have ht (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) : τ ∈ Ioc (0 : ℝ) (b - a) :=
    ⟨hδ.trans_le hτ.1, hτ.2⟩
  have hs (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) : b - τ ∈ Icc a b :=
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hus (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p b τ) :=
    hu.comp_contMDiff (f := fun x : M => (τ, x))
      (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht τ hτ, mem_univ x⟩)
  have hvmeas (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) :
      AEStronglyMeasurable (V τ) (riemannianVolumeMeasure I M (g (b - τ))) :=
    (contMDiff_slicePerelmanV (g (b - τ)) (hus τ hτ) (hp τ (ht τ hτ))
      (ht τ hτ).1).continuous.aestronglyMeasurable
  have hbound (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) (x : M) :
      |V τ x| ≤ A * terminalFirstOrderControl g K p b τ x + 2 * (b - a) * L τ x := by
    apply terminal_perelman_absolute_control g K p b (ht τ hτ).1 hτ.2 hR0
      (hus τ hτ) (hp τ (ht τ hτ)) _ x
    intro y
    apply (RicciFlow.Geometry.Curvature.abs_scalar_le_curvDerivNorm (g (b - τ)) y).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
      using hRm (b - τ) (hs τ hτ) y
  have hmain :=
    RicciFlow.Analysis.Integration.Integral.integrable_and_uniform_tails_of_two_majorants
    (fun τ => riemannianVolumeMeasure I M (g (b - τ))) (Icc δ (b - a))
    (fun r => (riemannianClosedBallOf (g b) p r)ᶜ) V (terminalFirstOrderControl g K p b) L
    hA (by positivity : 0 ≤ 2 * (b - a)) hvmeas hFi
    (fun τ hτ => (hLi τ hτ).1.abs) hbound hFT hLT
  let G := ∫ x, W x ∂riemannianVolumeMeasure I M (g b)
  have hG : 0 ≤ G := integral_nonneg hW0
  refine ⟨⟨A * G + 2 * (b - a) * CL + 1, by positivity, ?_⟩, hmain.2⟩
  intro τ hτ
  refine ⟨hmain.1 τ hτ, ?_⟩
  have hiF := (hFi τ hτ).const_mul A
  have hiL := (hLi τ hτ).1.abs.const_mul (2 * (b - a))
  have hh := integral_mono_ae (hmain.1 τ hτ).abs (hiF.add hiL)
    (Eventually.of_forall (hbound τ hτ))
  change (∫ x, |V τ x| ∂riemannianVolumeMeasure I M (g (b - τ))) ≤
    ∫ x, A * terminalFirstOrderControl g K p b τ x + 2 * (b - a) * L τ x
      ∂riemannianVolumeMeasure I M (g (b - τ)) at hh
  rw [integral_add hiF hiL, integral_const_mul, integral_const_mul] at hh
  have h₁ := mul_le_mul_of_nonneg_left (hWB τ hτ).2 hA
  have h₂ := mul_le_mul_of_nonneg_left (hLi τ hτ).2.2 (by positivity : 0 ≤ 2 * (b - a))
  dsimp only [V, L] at hh
  linarith only [hh, h₁, h₂]

end RicciFlow.Analysis.Heat.Evolving
