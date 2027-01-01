/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedPresentationSmoothBalls
import RicciFlow.Geometry.RicciFlow
import RicciFlow.Geometry.Flow.RicciFlow.CompactBounds
import RicciFlow.Geometry.Flow.RicciFlow.HamiltonGeometry
import RicciFlow.Analysis.Sobolev.LocalGeometry.StandardScale
import RicciFlow.Analysis.Parabolic.Kernel.UniformLocalSobolevGaussian

/-! # A physical Gaussian estimate on one compact Ricci-flow slab

The constants are constructed from the given compact flow. They are not claimed
uniform over a sequence of flows, nor Nash normalized.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Analysis.Sobolev RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
section General
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original supplied heat kernel has a Gaussian bound with constants chosen
before both physical poles and times. Compactness supplies the curvature bound;
actual Ricci flow supplies reference comparison, volume rate, and Sobolev data. -/
theorem closedRicciKernel_exists_physical_gaussian
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.IsRicciFlowOn g (Icc a b)) (hab : a < b)
    (hK : IsEvolvingHeatKernel g a b K) (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ Λ C : ℝ, 1 ≤ Λ ∧ 0 < C ∧ ∀ s t : ℝ, a ≤ s → s < t → t ≤ b →
      ∀ x y : M, K x t y s ≤
        C / Real.sqrt
          ((riemannianVolumeMeasure I M (g b)).real
            (riemannianBallOf (g b) x (Real.sqrt (t - s))) *
          (riemannianVolumeMeasure I M (g b)).real
            (riemannianBallOf (g b) y (Real.sqrt (t - s)))) *
        Real.exp (-(riemannianEDistOf (g b) x y).toReal ^ 2 / (8 * Λ * (t - s))) := by
  have hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b) :=
    hflow.locallySmooth a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩ hab.le
  have hnew : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a b) :=
    ⟨hg, hflow.equation⟩
  obtain ⟨B, hB, hRm'⟩ := hnew.exists_uniform_curvature_bound_of_compact hab
  have hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B := by
    simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] using hRm'
  have hc := RiemannianMetricComplete.of_compact (g b)
  obtain ⟨hRic, Λ, hΛ, hlower, hupper⟩ :=
    RicciFlow.Geometry.Flow.hamilton_reference_geometry g hab (by omega) hB hnew hc hRm
  let κ : ℝ := ((Module.finrank ℝ E : ℝ) - 1) * B
  let θ : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * B
  let S := uniformLocalSobolevCoefficient (Module.finrank ℝ E) (κ * (b - a))
  let n := localSobolevDimension (Module.finrank ℝ E)
  have hκ : 0 ≤ κ := mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E))) hB
  have hθ : 0 ≤ θ := mul_nonneg (sq_nonneg _) hB
  have hS : 0 ≤ S := (uniformLocalSobolevCoefficient_pos _ _).le
  have hn : 2 < n := (localSobolevDimension_bounds hdim).1
  refine ⟨Λ, uniformGaussianConstant n (Module.finrank ℝ E) Λ θ S κ (b - a), hΛ,
    uniformGaussianConstant_pos _ _ (by linarith) hdim hκ (by linarith), ?_⟩
  intro s t has hst htb x y
  apply kernel_gaussian_of_uniform_local_sobolev hK hg (g b) n hn x y
    (by linarith) hΛ hθ hS has hst htb
  · intro o r hr hscale f hf hfc hfs
    exact local_sobolev_standard_scale (g b) hc hdim hκ hr hscale o
      (ricciBoundedBelowOn_mono (subset_univ _) hRic) hf hfc hfs
  · intro v hv z w
    exact hlower v ⟨has.trans hv.1, hv.2.trans htb⟩ z w
  · intro v hv z w
    exact hupper v ⟨has.trans hv.1, hv.2.trans htb⟩ z w
  · intro v hv z
    exact RicciFlow.Geometry.Flow.abs_volume_rate_le_of_curvature_bound g hnew hRm
      ⟨has.trans_lt hv.1, hv.2.trans_le htb⟩ z
  · exact hdim
  · exact hκ
  · exact hRic

end General
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlowPair
  _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
attribute [local instance] borelOf
universe u
namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A Gaussian bound on each original row, using its original given kernel.
The constants can depend on the row; both physical poles and times are arbitrary. -/
theorem original_exists_physical_gaussian (hdim : 2 ≤ Module.finrank ℝ E) (n : ℕ) :
    ∃ Λ C : ℝ, 1 ≤ Λ ∧ 0 < C ∧ ∀ s t : ℝ,
      -((P.depth n : ℝ) + 1) ≤ s → s < t → t ≤ h → ∀ x y : N,
      P.originalKernel n x t y s ≤ C / Real.sqrt
        ((riemannianVolumeMeasure 𝓘(ℝ, E) N (P.metric n h)).real
          (riemannianBallOf (P.metric n h) x (Real.sqrt (t - s))) *
        (riemannianVolumeMeasure 𝓘(ℝ, E) N (P.metric n h)).real
          (riemannianBallOf (P.metric n h) y (Real.sqrt (t - s)))) *
        Real.exp (-(riemannianEDistOf (P.metric n h) x y).toReal ^ 2 /
          (8 * Λ * (t - s))) := by
  have hab : -((P.depth n : ℝ) + 1) < h := by
    have hn : 0 ≤ (P.depth n : ℝ) := by positivity
    linarith
  exact closedRicciKernel_exists_physical_gaussian (P.ricciFlow n) hab
    (P.originalKernel_on_slab n) hdim

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
