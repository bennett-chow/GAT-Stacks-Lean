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

/-- The same actual canonical kernel retains the later-volume mass bound,
the earlier-variable conjugate equation and compact terminal-data recovery.
No adjoint law for arbitrary nonintegrable continuous data is asserted. -/
theorem canonical_complete_adjoint_laws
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
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
        Integrable (fun x => K x t y s) (riemannianVolumeMeasure I M (g t)) ∧
        (∫ x, K x t y s ∂riemannianVolumeMeasure I M (g t)) ≤ Real.exp (C * (t - s))) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y,
        HasDerivWithinAt (fun r => K x t y r)
          (-laplacian (LeviCivita (g s)) (g s) (fun z => K x t z s) y -
            volumeRateWithin g a b s y * K x t y s) (Icc a t) s) ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        (∃ D : ℝ, 0 ≤ D ∧ ∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
          |(∫ x, K x t y s * f x ∂riemannianVolumeMeasure I M (g t)) - f y| ≤
            ODE.initialBarrier C D 0 (t - s)) ∧
        ∀ t ∈ Ioc a b, TendstoUniformly
          (fun s y => ∫ x, K x t y s * f x ∂riemannianVolumeMeasure I M (g t)) f
          (𝓝[Ico a t] t)) := by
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
  let C := (Module.finrank ℝ E : ℝ) * (2 * ((Module.finrank ℝ E : ℝ) - 1) * B) / 2
  have hC : 0 ≤ C := by
    have hn1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E)
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · intro s t has hst htb y
    have hh := hmassLater s t has hst htb y
    simpa only [he s t has hst htb] using hh
  · intro s t has hst htb x y
    have hd := (heq ((t, x), (s, y)) ⟨has, hst, htb⟩).2
    have hfun : (fun z => K' x t z s) = (fun z => K x t z s) :=
      funext (fun z => he s t has hst htb x z)
    have hevent : (fun r => K' x t y r) =ᶠ[𝓝[Icc a t] s] (fun r => K x t y r) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hst)]
        with r hr hrt
      exact he r t hr.1 hrt htb x y
    have hepoint := he s t has hst htb x y
    change HasDerivWithinAt (fun r => K' x t y r)
      (-laplacian (LeviCivita (g s)) (g s) (fun z => K' x t z s) y -
        volumeRateWithin g a b s y * K' x t y s) (Icc a t) s at hd
    rw [hfun, hepoint] at hd
    exact hd.congr_of_eventuallyEq hevent.symm hepoint.symm
  · intro f hf hfcomp
    obtain ⟨⟨D, hD, hbound⟩, _, hlim⟩ := hweakLater f hf hfcomp
    refine ⟨⟨D, hD, ?_⟩, ?_⟩
    · intro s t has hst htb y
      simpa only [he s t has hst htb] using hbound s t has hst htb y
    · intro t ht U hU
      filter_upwards [hlim t ht.1 ht.2 U hU, self_mem_nhdsWithin] with s hsu hs
      intro y
      simpa only [he s t hs.1 hs.2 ht.2] using hsu y

end RicciFlow.Analysis.Heat.Evolving
