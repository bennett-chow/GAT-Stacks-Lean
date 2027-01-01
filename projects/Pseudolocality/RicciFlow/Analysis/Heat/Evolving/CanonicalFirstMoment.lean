/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalOneVolumeGaussian
import RicciFlow.Analysis.Integration.MovingGaussianFirstMoment
import RicciFlow.Geometry.Flow.RicciFlow.HamiltonGeometry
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

/-! # Uniform one-volume bounds for the canonical complete kernel -/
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

/-- The actual canonical complete kernel has a uniformly bounded first
moment for every ordered pair of times and every center. Distances are measured
in the fixed terminal reference metric and integration uses the actual earlier
volume. Both integrability and the bound are produced from bounded curvature. -/
theorem canonical_complete_uniform_first_moment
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
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
      Integrable (fun y => K x t y s * (riemannianEDistOf (g b) x y).toReal)
        (riemannianVolumeMeasure I M (g s)) ∧
      (∫ y, K x t y s * (riemannianEDistOf (g b) x y).toReal
        ∂riemannianVolumeMeasure I M (g s)) ≤ D := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨C, c, hC, hc, hgauss⟩ := canonical_complete_one_volume_gaussian p g K hab hn
    hflow hcomplete hB hRm hKc hKd
  have hbb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  obtain ⟨hRic, Λ, hΛ, _, hmetric⟩ := hamilton_reference_geometry g hab (by omega) hB
    hflow (hcomplete b hbb) (fun t ht x => by
      simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
        using hRm t ht x)
  let S := Real.sqrt (b - a)
  let n := Module.finrank ℝ E
  let G := RicciFlow.Analysis.Integration.gaussianGrowthBound n (2 ^ n)
    (Real.sqrt B * ((n : ℝ) - 1)) (2 * c) S
  have hG : 0 ≤ G := by unfold G RicciFlow.Analysis.Integration.gaussianGrowthBound; positivity
  refine ⟨Real.sqrt (Λ ^ n) * C * (1 + 2 * c * S ^ 2) * G, by positivity, ?_⟩
  intro s t has hst htb x
  have hsab : s ∈ Icc a b := ⟨has, hst.le.trans htb⟩
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hτH : t - s ≤ b - a := by linarith
  have hm : Measurable (fun y => K x t y s) := by
    apply Continuous.measurable
    apply continuousOn_univ.mp
    change ContinuousOn (fun y => kernelUncurry K ((t, x), (s, y))) univ
    exact hKc.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun y _ => ⟨has, hst, htb⟩)
  have hRic' (y : M) (v : TangentSpace I y) :
      -(((n : ℝ) - 1) * (Real.sqrt B) ^ 2) * (g b).inner y v v ≤
        ricciTensor (g b) y v v := by
    rw [Real.sq_sqrt hB]
    exact hRic y (mem_univ _) v
  have hh := RicciFlow.Analysis.Integration.moving_gaussian_first_moment_bound
    (g b) (g s) (hcomplete b hbb) x (Real.sqrt_nonneg B) hC.le hc
    (Real.sqrt_pos.mpr hτ) (Real.sqrt_le_sqrt hτH)
    (lt_of_lt_of_le zero_lt_one hΛ) hRic' (hmetric s hsab) hm
    (fun y => (hgauss s t has hst htb x y).1)
    (fun y => by
      simpa only [Real.sq_sqrt hτ.le] using (hgauss s t has hst htb x y).2)
  exact hh

end RicciFlow.Analysis.Heat.Evolving
