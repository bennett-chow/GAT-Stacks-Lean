/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalPerelmanTerminal
import RicciFlow.Analysis.Heat.Evolving.CanonicalPerelmanIntegrability
import RicciFlow.Analysis.Entropy.ActualPerelmanRegularity
import RicciFlow.Analysis.Integration.Measure.MovingVolumeCompactTests
import RicciFlow.Analysis.Integration.Measure.SignedMovingTest
import RicciFlow.Analysis.Heat.Evolving.CanonicalWeightedEntropyTerminal
import RicciFlow.Analysis.Heat.Evolving.CanonicalScaledMixedTerminal
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteWeightedIdentities
import RicciFlow.Analysis.Calculus.WeightedEntropyScaledBoundary
import RicciFlow.Analysis.Heat.Evolving.CanonicalPerelmanMonotonicity
import RicciFlow.Analysis.Heat.Evolving.CanonicalPerelmanContinuity
import RicciFlow.Analysis.Heat.Evolving.CanonicalEntropyEnergy
import RicciFlow.Analysis.Heat.Evolving.CanonicalEntropyC1
import RicciFlow.Analysis.Heat.Evolving.CanonicalMixedContinuity
import RicciFlow.Analysis.Heat.Evolving.CanonicalEntropyDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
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

/-! # Continuity of the complete Perelman pairing -/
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

/-- The same weighted pairing converges to its actual compact initial test,
and that test integral is nonpositive. The signed density has uniformly bounded
absolute mass near this face; no finite ambient volume is required. -/
theorem canonical_complete_perelman_initial_test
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
    (hfpos : ∀ x, 0 ≤ f x) (hA : 0 ≤ A) (hfb : ∀ x, f x ≤ A) :
    let u := terminalDensity K p b
    let h := fun r => compactDataEvolution g K s f (b - r)
    let V := backwardPerelmanPairing g b u h
    let target := ∫ x, slicePerelmanV (g s) (u (b - s)) (b - s) x * f x
      ∂riemannianVolumeMeasure I M (g s)
    Tendsto V (𝓝[<] (b - s)) (𝓝 target) ∧ target ≤ 0 := by
  let u := terminalDensity K p b
  let v := fun τ => slicePerelmanV (g (b - τ)) (u τ) τ
  let h := fun r => compactDataEvolution g K s f (b - r)
  let μ := fun τ => riemannianVolumeMeasure I M (g (b - τ))
  let L := b - s
  have hL : 0 < L := sub_pos.mpr hs.2
  have hLfull : L ≤ b - a := by dsimp only [L]; linarith [hs.1]
  obtain ⟨hu, hp, _⟩ := canonical_complete_density_inputs p g K hab hn
    hflow hcomplete hB hRm hKc hKd
  have hvsm := actual_perelman_density_contMDiffOn g hflow Subset.rfl u hu hp
  have hvc : ContinuousOn (Function.uncurry v) (Ioc 0 (b - a) ×ˢ univ) := hvsm.continuousOn
  have hvfix : ContinuousOn (fun τ => ∫ x, v τ x * f x ∂μ τ) (Ioc 0 (b - a)) := by
    apply RicciFlow.Analysis.Integration.Measure.continuousOn_integral_moving_volume_compact
      (reversed_ricci_flow_locally_smooth g hflow) (g b)
      (τ := id) (F := fun τ x => v τ x * f x) continuousOn_id (fun _ ht => Ioc_subset_Icc_self ht)
      (hvc.mul (hf.continuous.comp continuous_snd).continuousOn) hfc
    intro τ hτ x hx
    simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hfixedlim : Tendsto (fun τ => ∫ x, v τ x * f x ∂μ τ)
      (𝓝[<] L) (𝓝 (∫ x, v L x * f x ∂μ L)) := by
    have hh := hvfix.continuousWithinAt ⟨hL, hLfull⟩
    have hh' := hh.mono (show Ioo 0 L ⊆ Ioc 0 (b - a) from
      fun τ hτ => ⟨hτ.1, hτ.2.le.trans hLfull⟩)
    change Tendsto _ (𝓝[Ioo 0 L] L) _ at hh'
    rwa [nhdsWithin_Ioo_eq_nhdsLT hL] at hh'
  obtain ⟨C, hC, hvbound⟩ := (canonical_complete_perelman_integrable_and_tails p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd (half_pos hL)
    ((half_le_self hL.le).trans hLfull)).1
  obtain ⟨_, _, _, _, huni, _, _⟩ := canonical_complete_heat_weight p g K hab hn
    hflow hcomplete hB hRm hKc hKd hs f hf hfc hfpos hA hfb
  have htime : Tendsto (fun τ : ℝ => b - τ) (𝓝[<] L) (𝓝[Ioc s b] s) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hh : Tendsto (fun τ : ℝ => b - τ) (𝓝[<] L) (𝓝 (b - L)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [L, sub_sub_cancel] using hh
    · filter_upwards [Ioo_mem_nhdsLT hL] with τ hτ
      exact ⟨by dsimp only [L] at hτ; linarith [hτ.2], by linarith [hτ.1]⟩
  have hunit : TendstoUniformly h f (𝓝[<] L) := by
    rw [Metric.tendstoUniformly_iff] at huni ⊢
    exact fun ε hε => htime.eventually (huni ε hε)
  have hi : ∀ᶠ τ in 𝓝[<] L, Integrable (v τ) (μ τ) ∧
      (∫ x, |v τ x| ∂μ τ) ≤ C ∧ Integrable (fun x => v τ x * h τ x) (μ τ) ∧
      Integrable (fun x => v τ x * f x) (μ τ) := by
    filter_upwards [Ioo_mem_nhdsLT (half_lt_self hL)] with τ hτ
    have ht : τ ∈ Ioo 0 (b - s) := ⟨(half_pos hL).trans hτ.1, hτ.2⟩
    have hh := hvbound τ ⟨hτ.1.le, hτ.2.le.trans hLfull⟩
    refine ⟨hh.1, hh.2, ?_, ?_⟩
    · exact (canonical_complete_perelman_pairing_identity p g K hab hn hflow hcomplete hB
        hRm hDRm hKc hKd hs f hf hfc hfpos hA hfb ht).1
    · exact hh.1.mul_bdd hf.continuous.aestronglyMeasurable (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hfpos x)] using hfb x)
  have hlim := RicciFlow.Analysis.Integration.Measure.tendsto_integral_signed_density_mul_of_uniform
    μ v h f hC.le hi hunit hfixedlim
  have hnonpos := (canonical_complete_perelman_terminal p g K hab hn hflow hcomplete hB hRm
    hDRm hKc hKd hs f hf hfc hfpos hA hfb).1
  have hsign : (∫ x, v L x * f x ∂μ L) ≤ 0 := le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT hL] with τ hτ
    exact hnonpos τ hτ)
  dsimp only [v, μ] at hlim hsign
  rw [show b - L = s by dsimp only [L]; ring] at hlim hsign
  exact ⟨hlim, hsign⟩

end RicciFlow.Analysis.Heat.Evolving
