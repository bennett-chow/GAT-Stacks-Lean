/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompactAdjointData
import RicciFlow.Analysis.Heat.Evolving.CanonicalAdjointLaws
import RicciFlow.Analysis.Heat.Evolving.CanonicalHeatWeightLaws
import RicciFlow.Analysis.Heat.Evolving.CompactAdjointEquation
import RicciFlow.Analysis.Heat.Evolving.ContinuousTerminalTrace
import RicciFlow.Analysis.Parabolic.Kernel.CompleteRoughGaussianProducer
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

/-- Compact terminal-data adjoint evolution in the actual backward time
variable is a bounded conjugate solution, continuous through the initial datum.
The metric remains the original Ricci flow evaluated at reversed times. -/
theorem canonical_complete_compact_adjoint_backward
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
    {δ T : ℝ} (hδ : 0 < δ) (hδT : δ < T) (hT : T < b - a)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    let w := fun τ => compactAdjointEvolution g K (b - δ) f (b - τ)
    ContinuousOn (Function.uncurry w) (Icc δ T ×ˢ univ) ∧
    (∀ τ ∈ Ioo δ T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w τ)) ∧
    (∀ τ ∈ Ioo δ T, ∀ x, HasDerivAt (fun r => w r x)
      (laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (w τ) x -
        metricScalarAt (g (b - τ)) x * w τ x) τ) ∧
    (∃ A : ℝ, ∀ τ ∈ Icc δ T, ∀ x, |w τ x| ≤ A) ∧
    (∀ x, w δ x = f x) := by
  have ht : b - δ ∈ Ioc a b := ⟨by linarith, by linarith⟩
  obtain ⟨hwc, hws, hwd, ⟨A, hA, hwb⟩, hwi⟩ :=
    canonical_complete_compact_adjoint_data p g K hab hn hflow hcomplete hB hRm hKc hKd
      ht hf hc
  have hmap (τ : ℝ) (hτ : τ ∈ Icc δ T) : b - τ ∈ Icc a (b - δ) :=
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hopen (τ : ℝ) (hτ : τ ∈ Ioo δ T) : b - τ ∈ Ioo a (b - δ) :=
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hS : IsSolutionOn S := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
  dsimp only
  refine ⟨?_, ?_, ?_, ⟨A, fun τ hτ x => hwb (b - τ) (hmap τ hτ) x⟩, hwi⟩
  · exact hwc.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      (fun q hq => ⟨hmap q.1 hq.1, hq.2⟩)
  · intro τ hτ
    exact hws.comp_contMDiff (f := fun x : M => (b - τ, x))
      (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨hopen τ hτ, mem_univ x⟩)
  · intro τ hτ x
    have hs : b - τ ∈ Ioo a b := ⟨(hopen τ hτ).1, by linarith [hτ.1]⟩
    have hr := volumeRateWithin_eq_neg_scalar S hS hs hs x
    change volumeRateWithin g a b (b - τ) x = -metricScalarAt (g (b - τ)) x at hr
    have hd := hwd (b - τ) (hopen τ hτ) x
    rw [hr] at hd
    convert hd.comp τ ((hasDerivAt_id τ).const_sub b) using 1
    · rfl
    · ring

end RicciFlow.Analysis.Heat.Evolving
