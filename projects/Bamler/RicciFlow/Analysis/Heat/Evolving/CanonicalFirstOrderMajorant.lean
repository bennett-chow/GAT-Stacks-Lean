/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.MovingGaussianWindowMajorant
import RicciFlow.Geometry.Flow.RicciFlow.HamiltonGeometry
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

/-! # Fixed-measure first-order majorant for the canonical complete kernel -/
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

/-- One integrable fixed-volume majorant controls all first-order canonical
terms after the actual moving volume density is included. -/
theorem canonical_complete_first_order_majorant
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
    ∃ W : M → ℝ, (∀ x, 0 ≤ W x) ∧ Integrable W (riemannianVolumeMeasure I M (g b)) ∧
      (∀ τ ∈ Icc δ (b - a), ∀ x,
        riemannianVolumeDensity (g b) (g (b - τ)) x *
          terminalFirstOrderControl g K p b τ x ≤ W x) ∧
      (∀ τ ∈ Icc δ (b - a),
        Integrable (terminalFirstOrderControl g K p b τ)
          (riemannianVolumeMeasure I M (g (b - τ))) ∧
        (∫ x, terminalFirstOrderControl g K p b τ x
          ∂riemannianVolumeMeasure I M (g (b - τ))) ≤
          ∫ x, W x ∂riemannianVolumeMeasure I M (g b)) := by
  obtain ⟨hu, hp, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨C, c, hC, hc, hb⟩ := canonical_complete_first_order_gaussian p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  have ht (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) : τ ∈ Ioc (0 : ℝ) (b - a) :=
    ⟨hδ.trans_le hτ.1, hτ.2⟩
  have hs (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) : b - τ ∈ Icc a b :=
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hnonneg (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) (x : M) :
      0 ≤ terminalFirstOrderControl g K p b τ x :=
    (terminal_first_order_control_bounds g K p b τ x (hp τ (ht τ hτ) x)).1
  have henv (τ : ℝ) (hτ : τ ∈ Icc δ (b - a)) (x : M) :
      |terminalFirstOrderControl g K p b τ x| ≤ (4 * C) *
        τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(riemannianEDistOf (g b) p x).toReal ^ 2 / (c * τ)) := by
    rw [abs_of_nonneg (hnonneg τ hτ x)]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hb τ hτ x
    dsimp only [terminalFirstOrderControl]
    nlinarith only [h₁, h₂, h₃, h₄]
  obtain ⟨hRic, Λ, hΛ, _, hupper⟩ := hamilton_reference_geometry g hab (by omega) hB
    hflow (hcomplete b ⟨hab.le, le_rfl⟩) (fun t ht x => by
      simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
        using hRm t ht x)
  have hκ : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) * B :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E))) hB
  obtain ⟨W, hW0, hWi, hWb, hWB⟩ :=
    RicciFlow.Analysis.Integration.moving_gaussian_window_majorant (g b)
      (fun τ => g (b - τ)) (hcomplete b ⟨hab.le, le_rfl⟩) hn p
      (terminalFirstOrderControl g K p b) hκ (by positivity : 0 ≤ 4 * C) hc hδ hδT
      (zero_lt_one.trans_le hΛ) (fun x v => hRic x (mem_univ x) v)
      (fun τ hτ => hupper (b - τ) (hs τ hτ))
      (fun τ hτ => (terminal_first_order_control_continuous g K p b (ht τ hτ).1
        (hu.comp_contMDiff (f := fun x : M => (τ, x))
          (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht τ hτ, mem_univ x⟩))
        (hp τ (ht τ hτ))).measurable) henv
  refine ⟨W, hW0, hWi, ?_, ?_⟩
  · intro τ hτ x
    simpa only [abs_of_nonneg (hnonneg τ hτ x)] using hWb τ hτ x
  · intro τ hτ
    simpa only [abs_of_nonneg (hnonneg τ hτ _)] using hWB τ hτ

end RicciFlow.Analysis.Heat.Evolving
