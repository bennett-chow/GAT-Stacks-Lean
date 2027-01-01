/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteLaplacian
import RicciFlow.Analysis.Heat.Evolving.CanonicalFirstOrderTails
import RicciFlow.Analysis.Heat.Evolving.CanonicalFirstOrderMajorant
import RicciFlow.Analysis.Integration.ByParts.UniformLaplacianTails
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

/-! # Absolute Laplacian control for the canonical complete kernel -/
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

/-- The canonical complete density has an absolutely integrable Laplacian,
zero total Laplacian, and one L1 bound on the entire positive-time window. -/
theorem canonical_complete_laplacian_integrable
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
    ∃ C > (0 : ℝ), ∀ τ ∈ Icc δ (b - a),
      let Δu := laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (terminalDensity K p b τ)
      let μ := riemannianVolumeMeasure I M (g (b - τ))
      Integrable Δu μ ∧ (∫ x, Δu x ∂μ) = 0 ∧ (∫ x, |Δu x| ∂μ) ≤ C := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨hu, hp, _, hm, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨C, hC, hlower⟩ := canonical_complete_laplacian_lower_on_window p g K hab hn
    hflow hcomplete hB hRm hKc hKd δ hδ
  obtain ⟨_, hi, _⟩ := canonical_complete_first_order_tails p g K hab hn hflow hcomplete
    hB hRm hDRm hKc hKd hδ hδT
  refine ⟨2 * C, by positivity, ?_⟩
  intro τ hτ
  have ht : τ ∈ Ioc (0 : ℝ) (b - a) := ⟨hδ.trans_le hτ.1, hτ.2⟩
  have hs : b - τ ∈ Icc a b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p b τ) :=
    hu.comp_contMDiff (f := fun x : M => (τ, x))
    (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hh := RicciFlow.Analysis.Integration.ByParts.integrable_laplacian_and_integral_eq_zero
    (g (b - τ)) (hcomplete (b - τ) hs) p hus ((hm τ ht).1.const_mul C)
    (fun x => mul_nonneg hC.le (hp τ ht x).le)
    (fun x => by simpa only [neg_mul] using hlower τ hτ x) (hi τ hτ).2.2.2
  refine ⟨hh.1, hh.2.1, ?_⟩
  simpa only [integral_const_mul, (hm τ ht).2, mul_one] using hh.2.2

/-- Absolute Laplacian tails of the same canonical kernel vanish uniformly
on every positive-time window, including the oldest face. -/
theorem canonical_complete_laplacian_tails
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
    ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ τ ∈ Icc δ (b - a),
      (∫ x in (riemannianClosedBallOf (g b) p R)ᶜ,
        |laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (terminalDensity K p b τ) x|
        ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ ε := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨hu, hp, _, hm, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨C, hC, hlower⟩ := canonical_complete_laplacian_lower_on_window p g K hab hn
    hflow hcomplete hB hRm hKc hKd δ hδ
  obtain ⟨hi, hcomp, htail⟩ := canonical_complete_first_order_tails p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨W, _, _, _, hWB⟩ := canonical_complete_first_order_majorant p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨_, Λ, hΛ, hmetric, _⟩ := hamilton_reference_geometry g hab (by omega) hB
    hflow (hcomplete b ⟨hab.le, le_rfl⟩) (fun t ht x => by
      simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
        using hRm t ht x)
  have ht (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) : τ ∈ Ioc (0 : ℝ) (b - a) :=
    ⟨hδ.trans_le hτ.1, hτ.2⟩
  have hs (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) : b - τ ∈ Icc a b :=
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  apply RicciFlow.Analysis.Integration.ByParts.uniform_absolute_laplacian_tails
    (g b) (fun τ => g (b - τ)) (hcomplete b ⟨hab.le, le_rfl⟩) p (Icc δ (b - a))
    (terminalDensity K p b) (fun τ x => C * terminalDensity K p b τ x)
    (G := ∫ x, W x ∂riemannianVolumeMeasure I M (g b)) (zero_lt_one.trans_le hΛ)
    (fun τ hτ => hcomplete (b - τ) (hs τ hτ))
    (fun τ hτ => hmetric (b - τ) (hs τ hτ))
    (fun τ hτ => hu.comp_contMDiff (f := fun x : M => (τ, x))
      (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht τ hτ, mem_univ x⟩))
    (fun τ hτ => (hm τ (ht τ hτ)).1.const_mul C)
    (fun τ hτ x => mul_nonneg hC.le (hp τ (ht τ hτ) x).le)
    (fun τ hτ x => by simpa only [neg_mul] using hlower τ hτ x)
    (fun τ hτ => (hcomp τ hτ).2.2.2)
  · intro τ hτ
    apply le_trans _ (hWB τ hτ).2
    apply integral_mono_ae (hcomp τ hτ).2.2.2 (hi τ hτ)
    apply Eventually.of_forall
    intro x
    have hb := (terminal_first_order_control_bounds g K p b τ x (hp τ (ht τ hτ) x)).2.2.2.2
    simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using hb
  · intro ε hε
    obtain ⟨R₀, hR₀, hRtail⟩ := htail (ε / C) (div_pos hε hC)
    refine ⟨R₀, hR₀, ?_⟩
    intro R hR τ hτ
    rw [integral_const_mul]
    have hle : (∫ x in (riemannianClosedBallOf (g b) p R)ᶜ, terminalDensity K p b τ x
        ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ ε / C := by
      apply le_trans _ (hRtail R hR τ hτ)
      apply integral_mono_ae (hm τ (ht τ hτ)).1.integrableOn (hi τ hτ).integrableOn
      apply Eventually.of_forall
      intro x
      exact (le_abs_self _).trans
        (terminal_first_order_control_bounds g K p b τ x (hp τ (ht τ hτ) x)).2.1
    exact (mul_le_mul_of_nonneg_left hle hC.le).trans_eq (mul_div_cancel₀ ε hC.ne')

end RicciFlow.Analysis.Heat.Evolving
