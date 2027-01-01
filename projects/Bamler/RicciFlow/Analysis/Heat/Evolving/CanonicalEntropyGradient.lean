/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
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

/-! # Actual terminal entropy gradient integrability and tails -/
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

/-- The actual gradient norm of the terminal entropy density is integrable,
uniformly L1 bounded and has uniformly vanishing tails on positive-time windows. -/
theorem canonical_complete_entropy_gradient_integrable_and_tails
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
    let e := fun τ x => terminalPotential (Module.finrank ℝ E) K p b τ x *
      terminalDensity K p b τ x
    let N := fun τ x => Real.sqrt ((g (b - τ)).inner x
      (gradientFun (g (b - τ)) (e τ) x) (gradientFun (g (b - τ)) (e τ) x))
    (∃ C > (0 : ℝ), ∀ τ ∈ Icc δ (b - a),
      Integrable (N τ) (riemannianVolumeMeasure I M (g (b - τ))) ∧
      (∫ x, N τ x ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ C) ∧
    ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ τ ∈ Icc δ (b - a),
      (∫ x in (riemannianClosedBallOf (g b) p R)ᶜ, N τ x
        ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ ε := by
  dsimp only
  let e := fun τ x => terminalPotential (Module.finrank ℝ E) K p b τ x *
    terminalDensity K p b τ x
  let N := fun τ x => Real.sqrt ((g (b - τ)).inner x
    (gradientFun (g (b - τ)) (e τ) x) (gradientFun (g (b - τ)) (e τ) x))
  let H := fun τ x => (terminalPotential (Module.finrank ℝ E) K p b τ x) ^ 2 *
    terminalDensity K p b τ x
  obtain ⟨hu, hp, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨hDi, _, hDT⟩ := canonical_complete_first_order_tails p g K hab hn hflow
    hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨W, hW0, _, _, hWB⟩ := canonical_complete_first_order_majorant p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨⟨CH, hCH, hHi⟩, hHT⟩ := canonical_complete_squared_entropy_integrable_and_tails p g K
    hab hn hflow hcomplete hB hRm hKc hKd hδ hδT
  have ht (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) : τ ∈ Ioc (0 : ℝ) (b - a) :=
    ⟨hδ.trans_le hτ.1, hτ.2⟩
  have hus (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p b τ) :=
    hu.comp_contMDiff (f := fun x : M => (τ, x))
      (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht τ hτ, mem_univ x⟩)
  have hN0 (τ : ℝ) (x : M) : 0 ≤ N τ x := Real.sqrt_nonneg _
  have hm (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) :
      AEStronglyMeasurable (N τ) (riemannianVolumeMeasure I M (g (b - τ))) := by
    have hf := contMDiff_perelmanPotential (hus τ hτ) (hp τ (ht τ hτ))
      (ht τ hτ).1 (Module.finrank ℝ E)
    exact (Real.continuous_sqrt.comp
      (normGradSqFun_continuous (g (b - τ)) (hf.mul (hus τ hτ)))).aestronglyMeasurable
  have hb (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) (x : M) :
      |N τ x| ≤ 2 * terminalFirstOrderControl g K p b τ x + 1 * H τ x := by
    rw [abs_of_nonneg (hN0 τ x)]
    have hg := norm_gradient_perelman_entropy_le (g (b - τ)) (hus τ hτ)
      (hp τ (ht τ hτ)) (ht τ hτ).1 x
    have hd := terminal_first_order_control_bounds g K p b τ x (hp τ (ht τ hτ) x)
    have hE := (le_abs_self _).trans hd.2.2.2.1
    have hG := (le_abs_self _).trans hd.2.2.2.2
    have hH0 : 0 ≤ H τ x := mul_nonneg (sq_nonneg _) (hp τ (ht τ hτ) x).le
    change N τ x ≤ _ + (H τ x + _) / 2 at hg
    nlinarith only [hg, hE, hG, hd.1, hH0]
  have hmain :=
    RicciFlow.Analysis.Integration.Integral.integrable_and_uniform_tails_of_two_majorants
      (fun τ => riemannianVolumeMeasure I M (g (b - τ))) (Icc δ (b - a))
      (fun R => (riemannianClosedBallOf (g b) p R)ᶜ) N (terminalFirstOrderControl g K p b) H
      (by norm_num : (0 : ℝ) ≤ 2) zero_le_one hm hDi (fun τ hτ => (hHi τ hτ).1) hb hDT hHT
  let G := ∫ x, W x ∂riemannianVolumeMeasure I M (g b)
  have hG : 0 ≤ G := MeasureTheory.integral_nonneg hW0
  refine ⟨⟨2 * G + CH + 1, by positivity, ?_⟩, ?_⟩
  · intro τ hτ
    refine ⟨hmain.1 τ hτ, ?_⟩
    have hbound := integral_mono_ae (hmain.1 τ hτ).abs
      (((hDi τ hτ).const_mul 2).add ((hHi τ hτ).1.const_mul 1))
      (Eventually.of_forall (hb τ hτ))
    change (∫ x, |N τ x| ∂riemannianVolumeMeasure I M (g (b - τ))) ≤
      ∫ x, 2 * terminalFirstOrderControl g K p b τ x + 1 * H τ x
        ∂riemannianVolumeMeasure I M (g (b - τ)) at hbound
    rw [integral_add ((hDi τ hτ).const_mul 2) ((hHi τ hτ).1.const_mul 1),
      integral_const_mul, integral_const_mul, one_mul] at hbound
    simp only [abs_of_nonneg (hN0 τ _)] at hbound
    have h₁ := (hWB τ hτ).2
    have h₂ := (hHi τ hτ).2
    change (∫ x, N τ x ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ _
    dsimp only [G]
    linarith only [hbound, h₁, h₂]
  · intro ε hε
    obtain ⟨R₀, hR₀, hR⟩ := hmain.2 ε hε
    refine ⟨R₀, hR₀, ?_⟩
    intro R hR' τ hτ
    simpa only [abs_of_nonneg (hN0 τ _)] using hR R hR' τ hτ

end RicciFlow.Analysis.Heat.Evolving
