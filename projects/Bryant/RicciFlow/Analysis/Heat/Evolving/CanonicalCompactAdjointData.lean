/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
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

/-- Actual compact terminal-data adjoint evolution for the same canonical
complete kernel: continuity through both faces, interior smoothness and
conjugate equation, and a uniform amplitude bound on the closed slab. -/
theorem canonical_complete_compact_adjoint_data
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
    {t : ℝ} (ht : t ∈ Ioc a b) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    let w := compactAdjointEvolution g K t f
    ContinuousOn (Function.uncurry w) (Icc a t ×ˢ univ) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) (Ioo a t ×ˢ univ) ∧
    (∀ s ∈ Ioo a t, ∀ y, HasDerivAt (fun r => w r y)
      (-laplacian (LeviCivita (g s)) (g s) (w s) y - volumeRateWithin g a b s y * w s y) s) ∧
    (∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Icc a t, ∀ y, |w s y| ≤ A) ∧
    (∀ y, w t y = f y) := by
  obtain ⟨hsm, hpos, _⟩ :=
    canonical_complete_heat_weight_laws p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨C, hC, hmass, heq, herr⟩ :=
    canonical_complete_adjoint_laws p g K hab hn hflow hcomplete hB hRm hKc hKd
  obtain ⟨⟨D, hD, herror⟩, _⟩ := herr f hf hc
  dsimp only
  refine ⟨?_, contMDiffOn_compactAdjointEvolution_open hsm ht.2 hf.continuous hc, ?_, ?_, ?_⟩
  · apply continuousOn_closed_of_terminal_error (compactAdjointEvolution g K t f) f
      hf.continuous (fun y => by simp [compactAdjointEvolution])
      (continuousOn_compactAdjointEvolution_before_terminal hsm ht.2 hf.continuous hc)
      (fun s => ODE.initialBarrier C D 0 (t - s))
    · exact (ODE.initialBarrier_hasDerivAt C D 0 (t - t)).continuousAt.comp
        (continuousAt_const.sub continuousAt_id)
    · simp only [sub_self, ODE.initialBarrier_initial]
    · intro s hs y
      by_cases hst : s = t
      · simp [hst, compactAdjointEvolution, ODE.initialBarrier_initial]
      · simpa only [compactAdjointEvolution, ite_eq_right hst] using
          herror s t hs.1 (lt_of_le_of_ne hs.2 hst) ht.2 y
  · intro s hs y
    exact hasDerivAt_compactAdjointEvolution hsm
      (fun r hr x y => heq r t hr.1.le hr.2 ht.2 x y) ht.2 hs hf.continuous hc y
  · obtain ⟨A₀, hA₀⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
    let A := max A₀ 0
    have hA : 0 ≤ A := le_max_right _ _
    have hfA (x : M) : |f x| ≤ A := by
      by_cases hx : x ∈ tsupport f
      · exact (show |f x| ≤ A₀ by simpa only [Real.norm_eq_abs] using hA₀ x hx).trans
          (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
        exact hA
    have he1 : 1 ≤ Real.exp (C * (b - a)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hC (sub_nonneg.mpr hab.le))
    refine ⟨A * Real.exp (C * (b - a)), mul_nonneg hA (Real.exp_pos _).le, ?_⟩
    intro s hs y
    by_cases hst : s = t
    · simp only [hst, compactAdjointEvolution, ite_true]
      exact (hfA y).trans (by simpa using mul_le_mul_of_nonneg_left he1 hA)
    · have hst' : s < t := lt_of_le_of_ne hs.2 hst
      obtain ⟨hi, hm⟩ := hmass s t hs.1 hst' ht.2 y
      have hp := hi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hf.continuous hc
      have hb : |∫ x, K x t y s * f x ∂riemannianVolumeMeasure I M (g t)| ≤
          A * (∫ x, K x t y s ∂riemannianVolumeMeasure I M (g t)) := by
        calc
          _ ≤ ∫ x, |K x t y s * f x| ∂riemannianVolumeMeasure I M (g t) :=
            abs_integral_le_integral_abs
          _ ≤ ∫ x, A * K x t y s ∂riemannianVolumeMeasure I M (g t) :=
            integral_mono hp.abs (hi.const_mul A) (fun x => by
              rw [abs_mul, abs_of_nonneg (hpos s t hs.1 hst' ht.2 x y)]
              simpa only [mul_comm] using
                mul_le_mul_of_nonneg_left (hfA x) (hpos s t hs.1 hst' ht.2 x y))
          _ = _ := integral_const_mul _ _
      have hex : Real.exp (C * (t - s)) ≤ Real.exp (C * (b - a)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) hC)
      simpa only [compactAdjointEvolution, ite_eq_right hst] using
        hb.trans (mul_le_mul_of_nonneg_left (hm.trans hex) hA)
  · intro y
    simp only [compactAdjointEvolution, ite_true]

end RicciFlow.Analysis.Heat.Evolving
