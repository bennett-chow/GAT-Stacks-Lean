/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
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

/-! # Actual complete canonical entropy derivative -/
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

/-- The entropy pairing of the same complete canonical kernel and compact-data
heat weight has the actual Fisher-source derivative on the full positive open
backward interval. All integral and boundary hypotheses are produced here. -/
theorem canonical_complete_entropy_hasDerivAt_source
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
    (hfpos : ∀ x, 0 ≤ f x) (hA : 0 ≤ A) (hfb : ∀ x, f x ≤ A)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (b - s)) :
    let u := terminalDensity K p b
    let h := fun r => compactDataEvolution g K s f (b - r)
    HasDerivAt (backwardEntropyPairing g b u h)
      (∫ x, sliceEntropySource (g (b - τ)) (u τ) τ x * h τ x
        ∂riemannianVolumeMeasure I M (g (b - τ))) τ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let u := terminalDensity K p b
  let h := fun r => compactDataEvolution g K s f (b - r)
  let e := fun r x => perelmanPotential (Module.finrank ℝ E) r (u r) x * u r x
  let S := fun r => sliceEntropySource (g (b - r)) (u r) r
  obtain ⟨hu, hp, hueq, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨hh, hhA, hheq, hhG, _⟩ := canonical_complete_backward_weight p g K hab hn
    hflow hcomplete hB hRm hKc hKd hs f hf hfc hfpos hA hfb
  have hI : Ioo (0 : ℝ) (b - s) ⊆ Ioc (0 : ℝ) (b - a) := fun r hr =>
    ⟨hr.1, by linarith [hr.2, hs.1]⟩
  have hu' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioo 0 (b - s) ×ˢ univ) := hu.mono (prod_mono hI Subset.rfl)
  have hp' : ∀ r ∈ Ioo (0 : ℝ) (b - s), ∀ x, 0 < u r x := fun r hr => hp r (hI hr)
  have hueq' : ∀ r ∈ Ioo (0 : ℝ) (b - s), ∀ x, HasDerivAt (fun t => u t x)
      (laplacian (LeviCivita (g (b - r))) (g (b - r)) (u r) x -
        metricScalarAt (g (b - r)) x * u r x) r := by
    intro r hr x
    exact hueq r ⟨hr.1, by linarith [hr.2, hs.1]⟩ x
  have he : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e)
      (Ioo 0 (b - s) ×ˢ univ) :=
    (contMDiffOn_perelmanPotential_of_time_parameter hu' hp' contDiffOn_id
      (fun _ hr => hr.1) (Module.finrank ℝ E)).mul hu'
  let δ := τ / 2
  let T := (τ + (b - s)) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith [hτ.1]
  have hT : T ∈ Ioo (0 : ℝ) (b - s) := by dsimp only [T]; constructor <;> linarith [hτ.1, hτ.2]
  have hτJ : τ ∈ Ioo δ T := by dsimp only [δ, T]; constructor <;> linarith [hτ.1, hτ.2]
  have hJI : Ioo δ T ⊆ Ioo (0 : ℝ) (b - s) := fun r hr =>
    ⟨hδ.trans hr.1, hr.2.trans hT.2⟩
  have hJ : Ioo δ T ⊆ Icc δ (b - a) := fun r hr =>
    ⟨hr.1.le, by linarith [hr.2, hT.2, hs.1]⟩
  have hδT : δ ≤ b - a := (hJ hτJ).1.trans (hJ hτJ).2
  obtain ⟨W, _, hWi, _, hWB⟩ := canonical_complete_first_order_majorant p g K hab hn
    hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨_, hparts, _⟩ := canonical_complete_first_order_tails p g K hab hn hflow
    hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨⟨N, _, hN⟩, _⟩ := canonical_complete_entropy_gradient_integrable_and_tails p g K
    hab hn hflow hcomplete hB hRm hDRm hKc hKd hδ hδT
  obtain ⟨G, hG, hgBound⟩ := hhG T hT
  obtain ⟨_, Λ, hΛ, hmetric, _⟩ := hamilton_reference_geometry g hab (by omega) hB hflow
    (hcomplete b ⟨hab.le, le_rfl⟩) (fun r hr x => by
      simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
        using hRm r hr x)
  have hhJ : ContinuousOn (Function.uncurry h) (Ioo δ T ×ˢ univ) :=
    hh.continuousOn.mono (prod_mono (hJI.trans Ioo_subset_Ico_self) Subset.rfl)
  have hhAJ : ∀ r ∈ Ioo δ T, ∀ x, |h r x| ≤ A := fun r hr =>
    hhA r (Ioo_subset_Icc_self (hJI hr))
  obtain ⟨hSi, _, hST⟩ := canonical_complete_weighted_entropy_source p g K hab hn hflow
    hcomplete hB hRm hDRm hKc hKd hδ hδT hA hJ h hhJ hhAJ
  have hScont (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (b - s)) : Continuous (S r) :=
    (contMDiff_sliceEntropySource (g (b - r))
      (hu'.comp_contMDiff (f := fun x : M => (r, x))
        (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨hr, mem_univ x⟩)) (hp' r hr) r).continuous
  have hvi (r : ℝ) (hr : r ∈ Ioo δ T) :
      Integrable (e r) (riemannianVolumeMeasure I M (g (b - r))) := (hparts r (hJ hr)).2.1
  have hvBound (r : ℝ) (hr : r ∈ Ioo δ T) :
      (∫ x, |e r x| ∂riemannianVolumeMeasure I M (g (b - r))) ≤
        ∫ x, W x ∂riemannianVolumeMeasure I M (g b) := by
    apply le_trans (integral_mono_ae (hvi r hr).abs (hWB r (hJ hr)).1
      (Eventually.of_forall fun x =>
        (terminal_first_order_control_bounds g K p b r x (hp r (hI (hJI hr)) x)).2.2.1))
      (hWB r (hJ hr)).2
  have hd := complete_ricci_pairing_hasDerivAt g
    (hflow.mono (show Icc s b ⊆ Icc a b from fun r hr => ⟨hs.1.trans hr.1, hr.2⟩))
    e h S he (hh.mono (prod_mono Ioo_subset_Ico_self Subset.rfl)) hScont
    (fun r hr x => perelman_entropy_hasDerivAt g hs.2 u hu' hp' hueq' hr x) hheq
    (g b) (hcomplete b ⟨hab.le, le_rfl⟩) p isOpen_Ioo hJI
    (zero_lt_one.trans_le hΛ) hA hG
    (fun r hr => hmetric (b - r) ⟨by linarith [(hJ hr).2], by linarith [(hJI hr).1]⟩)
    hhAJ (fun r hr => hgBound r ⟨(hJI hr).1.le, hr.2.le⟩)
    hvi hvBound (fun r hr => (hN r (hJ hr)).1) (fun r hr => (hN r (hJ hr)).2)
    hSi hST hτJ
  exact hd

end RicciFlow.Analysis.Heat.Evolving
