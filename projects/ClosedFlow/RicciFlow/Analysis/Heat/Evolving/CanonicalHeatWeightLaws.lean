/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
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

/-- The canonical complete kernel supplies its genuine smoothness,
nonnegative conservative slices, composition and compact-data recovery estimate.
All laws refer to the same input kernel characterized by heat evolution. -/
theorem canonical_complete_heat_weight_laws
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
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b) ∧
    (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y, 0 ≤ K x t y s) ∧
    (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
      Integrable (fun y => K x t y s) (riemannianVolumeMeasure I M (g s)) ∧
      (∫ y, K x t y s ∂riemannianVolumeMeasure I M (g s)) = 1) ∧
    (∀ s r t, a ≤ s → s < r → r < t → t ≤ b → ∀ x y,
      K x t y s = ∫ z, K x t z r * K z r y s ∂riemannianVolumeMeasure I M (g r)) ∧
    (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
        |(∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (g s)) - f x| ≤ D * (t - s)) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨L, A, hmono, hcores, hcover, hgeometry, ι, hι, boxes, φ, K',
    hφ, hcoverB, hnhds, hjets, hpos, hpoint, hmass, hmassLater, hsm, hKs, heq, hlu,
    hweakEarlier, hweakLater, hdata, hfinite, hpole, hamp, hbarrier, hadjointBarrier,
    hconserved, hcomposition, hpositive, hcanonical, hrestriction, hleading, hdiag,
    hgauss⟩ := exists_canonical_complete_kernel_with_rough_gaussian p g hab hn
      hflow hcomplete hB hRm
  have hsame := hcanonical K hKc hKd
  have he (s t : ℝ) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
      K' x t y s = K x t y s :=
    hsame (x := ((t, x), (s, y))) ⟨has, hst, htb⟩
  have hef (s t : ℝ) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
      (fun y => K' x t y s) = (fun y => K x t y s) := funext (he s t has hst htb x)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hsm.congr (fun q hq => (hsame hq).symm)
  · intro s t has hst htb x y
    rw [← he s t has hst htb x y]
    exact (hpositive s t has hst htb x y).le
  · intro s t has hst htb x
    have hi := (hmass s t has hst htb x).1
    have hm := hconserved s t has hst htb x
    rw [hef s t has hst htb x] at hi hm
    exact ⟨hi, hm⟩
  · intro s r t has hsr hrt htb x y
    have hh := (hcomposition s r t has hsr hrt htb x y).2
    rw [he s t has (hsr.trans hrt) htb x y] at hh
    rw [hh]
    apply integral_congr_ae
    filter_upwards with z
    rw [he r t (has.trans hsr.le) hrt htb x z,
      he s r has hsr (hrt.le.trans htb) z y]
  · intro f hf hfcomp
    obtain ⟨D, hD, hb⟩ := (hweakEarlier f hf hfcomp).1
    refine ⟨D, hD, ?_⟩
    intro s t has hst htb x
    have hh := hb s t has hst htb x
    simpa only [he s t has hst htb x] using hh

end RicciFlow.Analysis.Heat.Evolving
