/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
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

/-! # Complete entropy for the kernel determined by actual heat evolution -/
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

/-- The same canonical complete terminal density has integrable density,
absolute entropy, Fisher density and gradient norm in one nonnegative control.
Its absolute spatial tails vanish uniformly on every positive backward-time
window in the actual moving volumes, with no heat-weight restriction. -/
theorem canonical_complete_first_order_tails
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
    (∀ τ ∈ Icc δ (b - a), Integrable (terminalFirstOrderControl g K p b τ)
      (riemannianVolumeMeasure I M (g (b - τ)))) ∧
    (∀ τ ∈ Icc δ (b - a),
      let u := terminalDensity K p b τ
      let Q := fun x => (g (b - τ)).inner x (gradientFun (g (b - τ)) u x)
        (gradientFun (g (b - τ)) u x)
      let μ := riemannianVolumeMeasure I M (g (b - τ))
      Integrable u μ ∧
        Integrable (fun x => terminalPotential (Module.finrank ℝ E) K p b τ x * u x) μ ∧
        Integrable (fun x => Q x / u x) μ ∧ Integrable (fun x => Real.sqrt (Q x)) μ) ∧
    ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ τ ∈ Icc δ (b - a),
      (∫ x in (riemannianClosedBallOf (g b) p R)ᶜ, terminalFirstOrderControl g K p b τ x
        ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ ε := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨hu, hp, heq, hm, P₀, hP₀, hamp⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨C, c, hC, hc, hb⟩ := canonical_complete_first_order_gaussian p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  have htime (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) : τ ∈ Ioc (0 : ℝ) (b - a) :=
    ⟨hδ.trans_le hτ.1, hτ.2⟩
  have hfc (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) :
      Continuous (terminalFirstOrderControl g K p b τ) :=
    terminal_first_order_control_continuous g K p b (htime τ hτ).1
      (hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun x => ⟨htime τ hτ, mem_univ x⟩)) (hp τ (htime τ hτ))
  have hnonneg (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) (x : M) :
      0 ≤ terminalFirstOrderControl g K p b τ x :=
    (terminal_first_order_control_bounds g K p b τ x (hp τ (htime τ hτ) x)).1
  have henv (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) (x : M) :
      |terminalFirstOrderControl g K p b τ x| ≤ (4 * C) *
        τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(riemannianEDistOf (g b) p x).toReal ^ 2 / (c * τ)) := by
    rw [abs_of_nonneg (hnonneg τ hτ x)]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hb τ hτ x
    dsimp only [terminalFirstOrderControl]
    nlinarith only [h₁, h₂, h₃, h₄]
  have hbb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  obtain ⟨hRic, hupper⟩ := complete_entropy_terminal_geometry g hab (by omega)
    hflow (hcomplete b hbb) hB hRm
  have hh := RicciFlow.Analysis.Integration.moving_gaussian_window_integrable_and_tails
    (g b) (fun τ => g (b - τ)) (hcomplete b hbb) p (terminalFirstOrderControl g K p b)
    hδ (Real.sqrt_nonneg B) (mul_nonneg (by norm_num) hC.le) hc (Real.exp_pos _)
    (fun τ hτ => hupper (b - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
    hRic (fun τ hτ => (hfc τ hτ).measurable) henv
  refine ⟨hh.1, ?_, ?_⟩
  · intro τ hτ
    exact terminal_first_order_components_integrable g K p b (htime τ hτ).1
      (hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun x => ⟨htime τ hτ, mem_univ x⟩)) (hp τ (htime τ hτ)) _ (hh.1 τ hτ)
  · intro ε hε
    obtain ⟨R₀, hR₀, htail⟩ := hh.2 ε hε
    refine ⟨R₀, hR₀, ?_⟩
    intro R hR τ hτ
    simpa only [abs_of_nonneg (hnonneg τ hτ _)] using htail R hR τ hτ

end RicciFlow.Analysis.Heat.Evolving
