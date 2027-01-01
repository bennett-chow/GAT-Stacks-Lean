/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalPerelmanGrowth
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompactAdjointBackward
import RicciFlow.Geometry.Flow.RicciFlow.CompleteConjugateComparison
import RicciFlow.Analysis.Entropy.ActualPerelmanRegularity
import RicciFlow.Analysis.Entropy.ActualPerelmanSource
import RicciFlow.Analysis.Heat.Evolving.CanonicalPerelmanUpper
import RicciFlow.Analysis.Integration.GaussianUpperDecay
import RicciFlow.Analysis.Integration.ActualUniformGaussianMajorant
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

/-- The actual complete canonical Perelman density lies below compact
adjoint evolution plus the exact exponential initial-error barrier. Every
geometric, growth and PDE input is supplied by the same canonical construction. -/
theorem canonical_complete_perelman_compact_comparison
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
    {δ T ε : ℝ} (hδ : 0 < δ) (hδT : δ < T) (hT : T < b - a)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hε : 0 ≤ ε)
    (hinit : ∀ x, RicciFlow.Analysis.Entropy.slicePerelmanV (g (b - δ))
      (terminalDensity K p b δ) δ x ≤ f x + ε) :
    ∀ τ ∈ Icc δ T, ∀ x,
      RicciFlow.Analysis.Entropy.slicePerelmanV (g (b - τ)) (terminalDensity K p b τ) τ x ≤
        compactAdjointEvolution g K (b - δ) f (b - τ) x +
          ε * Real.exp ((Module.finrank ℝ E : ℝ)^2 * B * (τ - δ)) := by
  let u := terminalDensity K p b
  let v := fun τ => RicciFlow.Analysis.Entropy.slicePerelmanV (g (b - τ)) (u τ) τ
  let w := fun τ => compactAdjointEvolution g K (b - δ) f (b - τ)
  obtain ⟨hu, hp, heq, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  have huopen : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioo 0 (b - a) ×ˢ univ) :=
    hu.mono (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl)
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      (Ioo 0 (b - a) ×ˢ univ) :=
    RicciFlow.Analysis.Entropy.actual_perelman_density_contMDiffOn g hflow
      Ioo_subset_Ioc_self u huopen (fun τ hτ => hp τ ⟨hτ.1, hτ.2.le⟩)
  have hwindow : Icc δ T ⊆ Ioo 0 (b - a) :=
    fun τ hτ => ⟨hδ.trans_le hτ.1, hτ.2.trans_lt hT⟩
  have hP (τ : ℝ) (hτ : τ ∈ Ioo 0 (b - a)) (x : M) :=
    RicciFlow.Analysis.Entropy.actual_conjugate_perelman_source_nonpos g hab hflow u
      huopen (fun r hr => hp r ⟨hr.1, hr.2.le⟩)
      (fun r hr y => by
        simpa only [metricCov, LeviCivita_eq_leviCivitaConnectionOfMetric] using heq r hr y)
      hτ x
  obtain ⟨hwc, hws, hwd, hwb, hwi⟩ :=
    canonical_complete_compact_adjoint_backward p g K hab hn hflow hcomplete hB hRm hKc hKd
      hδ hδT hT hf hc
  have hvb := (canonical_complete_perelman_upper_bounded_and_decay p g K hab hn hflow
    hcomplete hB hRm hDRm hKc hKd hδ (hδT.le.trans hT.le)).1
  apply complete_conjugate_comparison g hab hn hflow hcomplete hB
    (fun t ht x => by
      simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
        using hRm t ht x) hδ.le hδT.le hT.le v w
    (hv.continuousOn.mono (Set.prod_mono hwindow Subset.rfl)) hwc _ _ hws _ hwd _ hwb hε _
  · intro τ hτ x
    have hh : ContDiffOn ℝ ∞ (fun r => v r x) (Ioo 0 (b - a)) :=
      (hv.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun r hr => ⟨hr, mem_univ x⟩)).contDiffOn
    have hdt := hh.contDiffAt (isOpen_Ioo.mem_nhds (hwindow ⟨hτ.1.le, hτ.2.le⟩))
    exact hdt.differentiableAt (by simp)
  · intro τ hτ
    exact hv.comp_contMDiff (f := fun x : M => (τ, x))
      (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨hwindow ⟨hτ.1.le, hτ.2.le⟩, mem_univ x⟩)
  · intro τ hτ x
    have hh := hP τ (hwindow ⟨hτ.1.le, hτ.2.le⟩) x
    dsimp only at hh
    linarith only [hh]
  · obtain ⟨A, hA⟩ := hvb
    exact ⟨A, fun τ hτ => hA τ ⟨hτ.1, hτ.2.trans hT.le⟩⟩
  · intro x
    simpa only [w, hwi] using hinit x

end RicciFlow.Analysis.Heat.Evolving
