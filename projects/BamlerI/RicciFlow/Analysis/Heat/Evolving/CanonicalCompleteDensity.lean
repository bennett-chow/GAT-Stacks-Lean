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

/-- The same canonical complete kernel supplies all positive-time density
inputs for Hamilton and Fisher: actual equation and smoothness, unit mass and
a rough scalar amplitude. None of these conclusions is an input. -/
theorem canonical_complete_density_inputs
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
    let u := terminalDensity K p b
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioc 0 (b - a) ×ˢ univ) ∧
    (∀ τ ∈ Ioc 0 (b - a), ∀ x, 0 < u τ x) ∧
    (∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (metricCov (g (b - τ))) (g (b - τ)) (u τ) x -
        metricScalarAt (g (b - τ)) x * u τ x) τ) ∧
    (∀ τ ∈ Ioc 0 (b - a), Integrable (u τ) (riemannianVolumeMeasure I M (g (b - τ))) ∧
      (∫ x, u τ x ∂riemannianVolumeMeasure I M (g (b - τ))) = 1) ∧
    ∃ P : ℝ, 0 < P ∧ ∀ τ ∈ Ioc 0 (b - a), ∀ x,
      u τ x ≤ P * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨L, A, hmono, hcores, hcover, hgeometry, ι, hι, boxes, φ, K',
    hφ, hcoverB, hnhds, hjets, hpos, hpoint, hmass, hmassLater, hsm, hKs, heq, hlu,
    hweakEarlier, hweakLater, hdata, hfinite, hpole, hamp, hbarrier, hadjointBarrier,
    hconserved, hcomposition, hpositive, hcanonical, hrestriction, hleading, hdiag,
    hgauss⟩ := exists_canonical_complete_kernel_with_rough_gaussian p g hab hn
      hflow hcomplete hB hRm
  have hsame := hcanonical K hKc hKd
  have hbb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have htime (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (b - a)) :
      a ≤ b - τ ∧ b - τ < b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have heqK (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (b - a)) (y : M) :
      K' p b y (b - τ) = K p b y (b - τ) :=
    hsame (x := ((b, p), (b - τ, y))) ⟨(htime τ hτ).1, (htime τ hτ).2, le_rfl⟩
  have hefun (τ : ℝ) (hτ : τ ∈ Ioc 0 (b - a)) :
      terminalDensity K' p b τ = terminalDensity K p b τ := funext (heqK τ hτ)
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hS : IsSolutionOn S := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (terminalDensity_contMDiffOn hKs le_rfl p).congr
    intro q hq
    exact (heqK q.1 hq.1 q.2).symm
  · intro τ hτ x
    rw [← hefun τ hτ]
    exact hpositive (b - τ) b (htime τ hτ).1 (htime τ hτ).2 le_rfl p x
  · intro τ hτ x
    have ht : b - τ ∈ Ioo a b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hd := (heq ((b, p), (b - τ, x)) ⟨ht.1.le, ht.2, le_rfl⟩).2.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    have hr := volumeRateWithin_eq_neg_scalar S hS ht ht x
    change volumeRateWithin g a b (b - τ) x = -metricScalarAt (g (b - τ)) x at hr
    rw [hr] at hd
    have hrev := hd.comp τ ((hasDerivAt_id τ).const_sub b)
    have hdu : HasDerivAt (fun r => terminalDensity K' p b r x)
        (laplacian (metricCov (g (b - τ))) (g (b - τ)) (terminalDensity K' p b τ) x -
          metricScalarAt (g (b - τ)) x * terminalDensity K' p b τ x) τ := by
      change HasDerivAt (fun r => terminalDensity K' p b r x)
        ((-laplacian (LeviCivita (g (b - τ))) (g (b - τ))
          (terminalDensity K' p b τ) x -
          -metricScalarAt (g (b - τ)) x * terminalDensity K' p b τ x) * -1) τ at hrev
      apply hrev.congr_deriv
      simp only [metricCov, LeviCivita_eq_leviCivitaConnectionOfMetric]
      ring
    have hnear : (fun r => terminalDensity K p b r x) =ᶠ[𝓝 τ]
        (fun r => terminalDensity K' p b r x) := by
      filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with r hr
      exact (heqK r ⟨hr.1, hr.2.le⟩ x).symm
    rw [hefun τ ⟨hτ.1, hτ.2.le⟩] at hdu
    exact hdu.congr_of_eventuallyEq hnear
  · intro τ hτ
    rw [← hefun τ hτ]
    exact ⟨(hmass (b - τ) b (htime τ hτ).1 (htime τ hτ).2 le_rfl p).1,
      hconserved (b - τ) b (htime τ hτ).1 (htime τ hτ).2 le_rfl p⟩
  · have hP := (hgauss.2.2.2 p).1
    refine ⟨_, hP, ?_⟩
    intro τ hτ x
    have hh := (hgauss.2.2.1 (b - τ) b (htime τ hτ).1 (htime τ hτ).2 le_rfl p x).2.2.2
    simp only [sub_sub_cancel, heqK τ hτ x] at hh
    apply hh.trans
    apply mul_le_of_le_one_right (mul_nonneg hP.le (Real.rpow_nonneg hτ.1.le _))
    apply Real.exp_le_one_iff.mpr
    apply div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    exact mul_nonneg (by positivity) hτ.1.le

end RicciFlow.Analysis.Heat.Evolving
