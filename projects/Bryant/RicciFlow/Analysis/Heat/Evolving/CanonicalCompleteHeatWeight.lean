/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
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

/-- Revision 48's complete heat-weight contract, constructed from the same
canonical kernel. Only order-zero curvature bounds are needed. The final face
and initial uniform recovery are retained, with quadratic amplitude scaling. -/
theorem canonical_complete_heat_weight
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
    let h := compactDataEvolution g K s f
    IsHeatSolution g s b f h ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry h) (Ioc s b ×ˢ univ) ∧
    (∀ t ∈ Icc s b, ∀ x, 0 ≤ h t x ∧ h t x ≤ A) ∧
    (∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |h t x - f x| ≤ D * (t - s)) ∧
    TendstoUniformly h f (𝓝[Ioc s b] s) ∧
    (∀ t ∈ Ioc s b, ∀ x,
      (t - s) * (g t).inner x (gradientFun (g t) (h t) x)
        (gradientFun (g t) (h t) x) ≤ 2 * Real.exp (b - a) * A^2) ∧
    (∀ t ∈ Ico s b,
      Integrable (fun x => K p b x t * h t x) (riemannianVolumeMeasure I M (g t)) ∧
      (∫ x, K p b x t * h t x ∂riemannianVolumeMeasure I M (g t)) = h b p) := by
  obtain ⟨hsm, hp, hm, hcomp, hinit⟩ :=
    canonical_complete_heat_weight_laws p g K hab hn hflow hcomplete hB hRm hKc hKd
  have hmass (r t : ℝ) (har : a ≤ r) (hrt : r < t) (htb : t ≤ b) (x : M) :
      Integrable (fun y => K x t y r) (riemannianVolumeMeasure I M (g r)) ∧
        (∫ y, K x t y r ∂riemannianVolumeMeasure I M (g r)) ≤ 1 :=
    ⟨(hm r t har hrt htb x).1, (hm r t har hrt htb x).2.le⟩
  have hsol := (hKd f hf hfc s hs.1 hs.2.le).1
  have hhs := contMDiffOn_compactDataEvolution_positive (g := g) hsm hs.1 hf.continuous hfc
  have hbounds (t : ℝ) (ht : t ∈ Icc s b) (x : M) :
      0 ≤ compactDataEvolution g K s f t x ∧ compactDataEvolution g K s f t x ≤ A := by
    refine ⟨compactDataEvolution_nonneg (fun r hr => hp s r hs.1 hr.1 hr.2) hfpos ht x, ?_⟩
    have hh := compactDataEvolution_abs_le (fun r hr => hp s r hs.1 hr.1 hr.2)
      (fun r hr => hmass s r hs.1 hr.1 hr.2) hf.continuous hfc hA
      (fun y => by simpa only [abs_of_nonneg (hfpos y)] using hfb y) (g := g) ht x
    exact (le_abs_self _).trans hh
  obtain ⟨D, hD, hbound⟩ := hinit f hf hfc
  have hbound' (r t : ℝ) (har : a ≤ r) (hrt : r < t) (htb : t ≤ b) (x : M) :
      |compactDataEvolution g K r f t x - f x| ≤ D * (t - r) := by
    simpa only [compactDataEvolution, ite_eq_right hrt.ne'] using hbound r t har hrt htb x
  refine ⟨hsol, hhs, hbounds, ⟨D, hD, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht x
    by_cases hts : t = s
    · simp only [hts, compactDataEvolution, ite_true, sub_self, abs_zero, mul_zero, le_refl]
    · exact hbound' s t hs.1 (lt_of_le_of_ne ht.1 (Ne.symm hts)) ht.2 x
  · exact (uniform_pole_limits_of_affine_bound (fun r t => compactDataEvolution g K r f t)
      f hbound').1 s hs.1 hs.2
  · have hsub : Icc s b ⊆ Icc a b := fun t ht => ⟨hs.1.trans ht.1, ht.2⟩
    apply forward_heat_gradient_square_bound_positive_time g (show b - s ≤ b - a by linarith [hs.1])
      hn hB (hflow.mono hsub) (fun t ht => hcomplete t (hsub ht))
      (fun t ht x => by
        simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
          using hRm t (hsub ht) x) (compactDataEvolution g K s f) hhs
      (fun t ht x => (hbounds t (Ioc_subset_Icc_self ht) x).1)
      (fun t ht x => (hbounds t (Ioc_subset_Icc_self ht) x).2)
    intro t ht x
    simpa only [sliceLaplacian, metricCov, LeviCivita_eq_leviCivitaConnectionOfMetric] using
      hsol.equation t ht x
  · intro t ht
    by_cases hts : t = s
    · subst t
      refine ⟨?_, ?_⟩
      · simpa only [compactDataEvolution, ite_true, smul_eq_mul] using
          (hm s b hs.1 hs.2 le_rfl p).1.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
            hf.continuous hfc
      · simp only [compactDataEvolution, ite_true, ite_eq_right hs.2.ne']
    · exact complete_kernel_compact_data_duality hKc hp hmass
        (hcomp s t b hs.1 (lt_of_le_of_ne ht.1 (Ne.symm hts)) ht.2 le_rfl)
        hs.1 (lt_of_le_of_ne ht.1 (Ne.symm hts)) ht.2 le_rfl
        hf.continuous hfc hfpos hA hfb p

end RicciFlow.Analysis.Heat.Evolving
