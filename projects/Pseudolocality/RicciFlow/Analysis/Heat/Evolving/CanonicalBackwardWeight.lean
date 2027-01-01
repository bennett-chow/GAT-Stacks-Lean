/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteHeatWeight
import RicciFlow.Analysis.Heat.Evolving.CanonicalHeatWeightLaws
import RicciFlow.Analysis.Heat.Evolving.CompactDataJointSmooth
import RicciFlow.Analysis.Heat.Evolving.CompleteHeatWeightDuality
import RicciFlow.Analysis.Heat.Evolving.UniformPoleFromInitialBound
import RicciFlow.Analysis.Parabolic.Hamilton.PositiveHeatGradientBound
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
  {a b B : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- The same complete heat weight in backward time retains joint smoothness,
the actual backward heat equation, bounded amplitude, local gradient bounds and
exact pole duality, including the initial-test endpoint in the mass law. -/
theorem canonical_complete_backward_weight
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
    {s A : ℝ} (hs : s ∈ Ico a b) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfpos : ∀ x, 0 ≤ f x) (hA : 0 ≤ A) (hfb : ∀ x, f x ≤ A) :
    let h := fun τ => compactDataEvolution g K s f (b - τ)
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry h)
      (Ico 0 (b - s) ×ˢ univ) ∧
    (∀ τ ∈ Icc 0 (b - s), ∀ x, |h τ x| ≤ A) ∧
    (∀ τ ∈ Ioo 0 (b - s), ∀ x, HasDerivAt (fun r => h r x)
      (-laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (h τ) x) τ) ∧
    (∀ T ∈ Ioo 0 (b - s), ∃ G ≥ (0 : ℝ), ∀ τ ∈ Icc 0 T, ∀ x,
      (g (b - τ)).inner x (gradientFun (g (b - τ)) (h τ) x)
        (gradientFun (g (b - τ)) (h τ) x) ≤ G ^ 2) ∧
    (∀ τ ∈ Ioc 0 (b - s),
      Integrable (fun x => terminalDensity K p b τ x * h τ x)
        (riemannianVolumeMeasure I M (g (b - τ))) ∧
      (∫ x, terminalDensity K p b τ x * h τ x
        ∂riemannianVolumeMeasure I M (g (b - τ))) = h 0 p) := by
  obtain ⟨hsol, hsm, hb, _, _, hg, hm⟩ := canonical_complete_heat_weight p g K hab hn
    hflow hcomplete hB hRm hKc hKd hs f hf hfc hfpos hA hfb
  let h := fun τ => compactDataEvolution g K s f (b - τ)
  have ht (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) (b - s)) : b - τ ∈ Ioc s b :=
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hrev : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (b - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  refine ⟨hsm.comp hrev.contMDiffOn (fun p hp => ⟨ht p.1 hp.1, hp.2⟩), ?_, ?_, ?_, ?_⟩
  · intro τ hτ x
    have hx := hb (b - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ x
    simpa only [abs_of_nonneg hx.1] using hx.2
  · intro τ hτ x
    have hforward := hsol.equation (b - τ)
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ x
    simpa only [sliceLaplacian, metricCov, LeviCivita_eq_leviCivitaConnectionOfMetric]
      using hforward.comp_const_sub b τ
  · intro T hT
    let G := Real.sqrt (2 * Real.exp (b - a) * A ^ 2 / (b - s - T))
    have hd : 0 < b - s - T := by linarith [hT.2]
    have hnum : 0 ≤ 2 * Real.exp (b - a) * A ^ 2 := by positivity
    refine ⟨G, Real.sqrt_nonneg _, ?_⟩
    intro τ hτ x
    have hh := hg (b - τ) ⟨by linarith [hT.2, hτ.2], by linarith [hτ.1]⟩ x
    have hQ := metric_inner_self_nonneg (g (b - τ)) x
      (gradientFun (g (b - τ)) (h τ) x)
    dsimp only [G]
    rw [Real.sq_sqrt (div_nonneg hnum hd.le)]
    apply (le_div_iff₀ hd).mpr
    change (b - τ - s) * _ ≤ _ at hh
    nlinarith only [hh, hQ, hτ.2]
  · intro τ hτ
    have hh := hm (b - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    simpa only [terminalDensity, sub_zero] using hh

end RicciFlow.Analysis.Heat.Evolving
