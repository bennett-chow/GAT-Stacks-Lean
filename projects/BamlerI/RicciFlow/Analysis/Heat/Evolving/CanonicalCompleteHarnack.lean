/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalDerivativeHarnack
import RicciFlow.Geometry.Flow.RicciFlow.Estimates.TerminalShi
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction
import RicciFlow.Analysis.Heat.Evolving.CanonicalInitialTestEndpoint
import RicciFlow.Analysis.Integration.Measure.SmoothCompactSeparation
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

/-- The complete bounded-curvature Harnack inequality for the same canonical
kernel, with no derivative-bound hypothesis and including original time zero.
Shi estimates are used only on positive-time subslabs. -/
theorem canonical_complete_harnack
    (p : M) (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (hb : 0 < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc 0 b))
    (hcomplete : ∀ t ∈ Icc 0 b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc 0 b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B)
    (hKc : ContinuousOn (kernelUncurry K) (kernelDomain M 0 b))
    (hKd : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∀ s, 0 ≤ s → s ≤ b →
        IsHeatSolution g s b f (compactDataEvolution g K s f) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K s f t x| ≤ D)
    {τ : ℝ} (hτ : τ ∈ Ioc 0 b) (x : M) :
    slicePerelmanV (g (b - τ)) (terminalDensity K p b τ) τ x ≤ 0 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hinterior (r : ℝ) (hr : r ∈ Ioo 0 b) :
      slicePerelmanV (g (b - r)) (terminalDensity K p b r) r x ≤ 0 := by
    let σ := (b - r) / 2
    have hσ : 0 < σ := by dsimp only [σ]; linarith [hr.2]
    have hσb : σ < b := by dsimp only [σ]; linarith [hr.1, hr.2]
    have hsub : Icc σ b ⊆ Icc 0 b := Icc_subset_Icc hσ.le le_rfl
    have hD := hflow.global_curvature_derivatives_on_positive_time
      (show 0 < B + 1 by linarith) hσ hcomplete
      (fun t ht y => (hRm t ht y).trans (by linarith : B ≤ B + 1)) 1
    apply canonical_complete_derivative_bounded_harnack p g K hσb hn (hflow.mono hsub)
      (fun t ht => hcomplete t (hsub ht)) hB (fun t ht y => hRm t (hsub ht) y)
      hD (hKc.mono (kernelDomain_mono hσ.le le_rfl))
      (fun φ hφ hc s hσs hsb => hKd φ hφ hc s (hσ.le.trans hσs) hsb)
      (show r ∈ Ioc 0 (b - σ) from ⟨hr.1, by dsimp only [σ]; linarith [hr.2]⟩) x
  by_cases hτb : τ < b
  · exact hinterior τ ⟨hτ.1, hτb⟩
  have hτeq : τ = b := le_antisymm hτ.2 (le_of_not_gt hτb)
  subst τ
  obtain ⟨hu, hp, _⟩ := canonical_complete_density_inputs p g K hb hn
    hflow hcomplete hB hRm hKc hKd
  have hv := (actual_perelman_density_contMDiffOn g hflow Subset.rfl
    (terminalDensity K p b) hu hp).continuousOn
  have hc : ContinuousOn (fun r => slicePerelmanV (g (b - r)) (terminalDensity K p b r) r x)
      (Ioc 0 b) := by
    simpa only [sub_zero, Function.comp_def, id_eq] using
      hv.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨by simpa only [sub_zero, id_eq] using hr, mem_univ x⟩)
  have hh := (hc.continuousWithinAt ⟨hb, le_rfl⟩).mono Ioo_subset_Ioc_self
  change Tendsto _ (𝓝[Ioo 0 b] b) _ at hh
  rw [nhdsWithin_Ioo_eq_nhdsLT hb] at hh
  exact le_of_tendsto hh (by
    filter_upwards [Ioo_mem_nhdsLT hb] with r hr
    exact hinterior r hr)

/-- The same complete canonical kernel satisfies Harnack for every positive
terminal pole in the original slab, including the original initial slice. -/
theorem canonical_complete_harnack_at_terminal
    (p : M) (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc 0 b))
    (hcomplete : ∀ t ∈ Icc 0 b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc 0 b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B)
    (hKc : ContinuousOn (kernelUncurry K) (kernelDomain M 0 b))
    (hKd : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∀ s, 0 ≤ s → s ≤ b →
        IsHeatSolution g s b f (compactDataEvolution g K s f) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K s f t x| ≤ D)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {s : ℝ} (hs : s ∈ Ico 0 T) (x : M) :
    slicePerelmanV (g s) (fun y => K p T y s) (T - s) x ≤ 0 := by
  have hsub : Icc 0 T ⊆ Icc 0 b := Icc_subset_Icc le_rfl hT.2
  have hd : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ φ → HasCompactSupport φ →
      ∀ r, 0 ≤ r → r ≤ T →
        IsHeatSolution g r T φ (compactDataEvolution g K r φ) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc r T, ∀ y, |compactDataEvolution g K r φ t y| ≤ D := by
    intro φ hφ hc r hr hrT
    obtain ⟨hsol, D, hD, hbnd⟩ := hKd φ hφ hc r hr (hrT.trans hT.2)
    exact ⟨hsol.restrict_terminal hT.2, D, hD,
      fun t ht y => hbnd t ⟨ht.1, ht.2.trans hT.2⟩ y⟩
  have hh := canonical_complete_harnack p g K hT.1 hn (hflow.mono hsub)
    (fun t ht => hcomplete t (hsub ht)) hB (fun t ht y => hRm t (hsub ht) y)
    (hKc.mono (kernelDomain_mono le_rfl hT.2)) hd
    (show T - s ∈ Ioc 0 T from ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩) x
  have heq : terminalDensity K p T (T - s) = (fun y => K p T y s) := by
    funext y
    simp only [terminalDensity, sub_sub_cancel]
  rw [sub_sub_cancel, heq] at hh
  exact hh

end RicciFlow.Analysis.Heat.Evolving
