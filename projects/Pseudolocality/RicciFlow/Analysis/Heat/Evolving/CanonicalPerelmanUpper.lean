/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalFirstOrderGaussian
import RicciFlow.Analysis.Heat.Evolving.TerminalPerelmanUpper
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteLaplacian
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteDensity
import RicciFlow.Analysis.Heat.Evolving.CanonicalScalarGaussian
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

/-! # One-sided Gaussian bound for the actual complete Perelman density -/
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

/-- The actual canonical Perelman density has a one-sided Gaussian upper
bound on every positive-time window. This supplies maximum-principle growth
control without assuming a pointwise absolute Laplacian estimate. -/
theorem canonical_complete_perelman_upper_gaussian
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
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ τ ∈ Icc δ (b - a), ∀ x,
      RicciFlow.Analysis.Entropy.slicePerelmanV (g (b - τ))
        (terminalDensity K p b τ) τ x ≤
      C * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf (g b) p x).toReal ^ 2 / (c * τ)) := by
  obtain ⟨hu, hp, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨C, c, hC, hc, hb⟩ := canonical_complete_first_order_gaussian p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨D, hD, hL⟩ := canonical_complete_laplacian_lower_on_window p g K hab hn
    hflow hcomplete hB hRm hKc hKd δ hδ
  let R := (Module.finrank ℝ E : ℝ) ^ 2 * B
  let A := (b - a) * (1 + R + 2 * D) + 1
  have hR : 0 ≤ R := mul_nonneg (sq_nonneg _) hB
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A * (4 * C), c, by positivity, hc, ?_⟩
  intro τ hτ x
  have ht : τ ∈ Ioc (0 : ℝ) (b - a) := ⟨hδ.trans_le hτ.1, hτ.2⟩
  have hs : b - τ ∈ Icc a b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p b τ) :=
    hu.comp_contMDiff (f := fun x : M => (τ, x))
      (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hscalar (y : M) : |metricScalarAt (g (b - τ)) y| ≤ R := by
    apply (RicciFlow.Geometry.Curvature.abs_scalar_le_curvDerivNorm (g (b - τ)) y).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
      using hRm (b - τ) hs y
  have hv := terminal_perelman_upper_control g K p b ht.1 hτ.2 hR hD.le
    hus (hp τ ht) hscalar (hL τ hτ) x
  have henv : terminalFirstOrderControl g K p b τ x ≤ (4 * C) *
      τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf (g b) p x).toReal ^ 2 / (c * τ)) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hb τ hτ x
    dsimp only [terminalFirstOrderControl]
    nlinarith only [h₁, h₂, h₃, h₄]
  have hh := mul_le_mul_of_nonneg_left henv hA.le
  exact hv.trans (by simpa only [mul_assoc] using hh)

end RicciFlow.Analysis.Heat.Evolving
