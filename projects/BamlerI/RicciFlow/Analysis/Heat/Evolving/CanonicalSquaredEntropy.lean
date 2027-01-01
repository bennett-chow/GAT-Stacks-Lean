/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompleteSquaredEntropyEnvelope
import RicciFlow.Analysis.Heat.Evolving.CanonicalFirstOrderMajorant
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

/-! # Squared terminal entropy on the canonical complete flow -/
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

/-- Squared terminal entropy has a pure upper Gaussian envelope without any
positive lower bound on the kernel. Only curvature order zero is used. -/
theorem canonical_complete_squared_entropy_gaussian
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
:
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ τ ∈ Ioc (0 : ℝ) (b - a), ∀ x,
      (terminalPotential (Module.finrank ℝ E) K p b τ x) ^ 2 * terminalDensity K p b τ x ≤
        C * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(riemannianEDistOf (g b) p x).toReal ^ 2 / (c * τ)) := by
  obtain ⟨_, hp, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨P, c, hP, hc, hgauss⟩ :=
    canonical_complete_scalar_gaussian p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨C, hC, hb⟩ := terminal_squared_entropy_gaussian_envelope (Module.finrank ℝ E)
    K p b (fun x => (riemannianEDistOf (g b) p x).toReal) hP.le hc
    (fun τ hτ x => (hp τ hτ x).le) hgauss
  refine ⟨C + 1, 2 * c, by positivity, by positivity, ?_⟩
  intro τ hτ x
  apply (hb τ hτ x).trans
  rw [mul_assoc (2 : ℝ) c τ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1)
      (Real.rpow_nonneg hτ.1.le _)) (Real.exp_pos _).le

/-- Squared terminal entropy is genuinely integrable, uniformly L1 bounded,
and has uniformly vanishing spatial tails on positive-time windows. -/
theorem canonical_complete_squared_entropy_integrable_and_tails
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
    {δ : ℝ} (hδ : 0 < δ) (hδT : δ ≤ b - a) :
    (∃ C > (0 : ℝ), ∀ τ ∈ Icc δ (b - a),
      Integrable (fun x => (terminalPotential (Module.finrank ℝ E) K p b τ x) ^ 2 *
        terminalDensity K p b τ x) (riemannianVolumeMeasure I M (g (b - τ))) ∧
      (∫ x, (terminalPotential (Module.finrank ℝ E) K p b τ x) ^ 2 *
        terminalDensity K p b τ x ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ C) ∧
    ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ τ ∈ Icc δ (b - a),
      (∫ x in (riemannianClosedBallOf (g b) p R)ᶜ,
        (terminalPotential (Module.finrank ℝ E) K p b τ x) ^ 2 * terminalDensity K p b τ x
        ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ ε := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨hu, hp, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨C, c, hC, hc, hgauss⟩ := canonical_complete_squared_entropy_gaussian p g K hab hn
    hflow hcomplete hB hRm hKc hKd
  let F := fun τ x => (terminalPotential (Module.finrank ℝ E) K p b τ x) ^ 2 *
    terminalDensity K p b τ x
  have ht (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) : τ ∈ Ioc (0 : ℝ) (b - a) :=
    ⟨hδ.trans_le hτ.1, hτ.2⟩
  have hs (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) : b - τ ∈ Icc a b :=
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hF0 (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) (x : M) : 0 ≤ F τ x :=
    mul_nonneg (sq_nonneg _) (hp τ (ht τ hτ) x).le
  have hm (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) : Measurable (F τ) := by
    have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p b τ) :=
      hu.comp_contMDiff (f := fun x : M => (τ, x))
        (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht τ hτ, mem_univ x⟩)
    have hf := RicciFlow.Analysis.Entropy.contMDiff_perelmanPotential hus
      (hp τ (ht τ hτ)) (ht τ hτ).1 (Module.finrank ℝ E)
    exact ((hf.continuous.pow 2).mul hus.continuous).measurable
  have henv (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) (x : M) : |F τ x| ≤
      C * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf (g b) p x).toReal ^ 2 / (c * τ)) := by
    rw [abs_of_nonneg (hF0 τ hτ x)]
    exact hgauss τ (ht τ hτ) x
  obtain ⟨hRic, Λ, hΛ, _, hupper⟩ := hamilton_reference_geometry g hab (by omega) hB
    hflow (hcomplete b ⟨hab.le, le_rfl⟩) (fun t ht x => by
      simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
        using hRm t ht x)
  have hκ : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) * B :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E))) hB
  obtain ⟨W, hW0, _, _, hWB⟩ := RicciFlow.Analysis.Integration.moving_gaussian_window_majorant
    (g b) (fun τ => g (b - τ)) (hcomplete b ⟨hab.le, le_rfl⟩) hn p F hκ hC.le hc hδ hδT
    (zero_lt_one.trans_le hΛ) (fun x v => hRic x (mem_univ x) v)
    (fun τ hτ => hupper (b - τ) (hs τ hτ)) hm henv
  obtain ⟨hRic', hupper'⟩ := complete_entropy_terminal_geometry g hab (by omega) hflow
    (hcomplete b ⟨hab.le, le_rfl⟩) hB hRm
  have htails := RicciFlow.Analysis.Integration.moving_gaussian_window_integrable_and_tails
    (g b) (fun τ => g (b - τ)) (hcomplete b ⟨hab.le, le_rfl⟩) p F hδ
    (Real.sqrt_nonneg B) hC.le hc (Real.exp_pos _)
    (fun τ hτ => hupper' (b - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) hRic' hm henv
  refine ⟨⟨(∫ x, W x ∂riemannianVolumeMeasure I M (g b)) + 1,
    (by
      have hh : 0 ≤ ∫ x, W x ∂riemannianVolumeMeasure I M (g b) :=
        MeasureTheory.integral_nonneg hW0
      linarith), ?_⟩, ?_⟩
  · intro τ hτ
    refine ⟨(hWB τ hτ).1, ?_⟩
    have hb := (hWB τ hτ).2
    simp only [abs_of_nonneg (hF0 τ hτ _)] at hb
    exact hb.trans (by linarith)
  · intro ε hε
    obtain ⟨R₀, hR₀, hR⟩ := htails.2 ε hε
    refine ⟨R₀, hR₀, ?_⟩
    intro R hR' τ hτ
    simpa only [abs_of_nonneg (hF0 τ hτ _)] using hR R hR' τ hτ

end RicciFlow.Analysis.Heat.Evolving
