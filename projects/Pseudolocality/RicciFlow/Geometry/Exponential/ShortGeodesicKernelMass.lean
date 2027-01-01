/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.FiberSum.CountingBounds
import RicciFlow.Analysis.Integration.Parametric.CountingMassBounds
import RicciFlow.Analysis.Integration.Parametric.DensityBounds
import RicciFlow.Geometry.Exponential.UniformShortGeodesicKernel
import RicciFlow.Analysis.Cutoff.SmoothRelativeProfile
import Mathlib.Analysis.InnerProductSpace.Calculus
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import RicciFlow.Analysis.Manifold.CompactBranchPushforward
import RicciFlow.Analysis.Integration.FiberSum.CompactSupport
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.LocalJacobi
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.ClosedBallImage

/-! # Uniform mass bounds for the actual short-geodesic kernel -/
set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open RicciFlow.Analysis.Cutoff
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The actual kernel lies between the multiplicities of two nested tangent
balls. Both counts include every short geodesic, including nonminimizing ones. -/
theorem shortGeodesicKernel_count_bounds
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) {r : ℝ} (hr : 0 < r)
    (p : M) (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hg p) (Metric.ball (0 : E) r)) (y : M) :
    (Metric.closedBall (0 : E) (r / 4) ∩ (intrinsicFramedExp g hg p) ⁻¹' {y}).encard.toENNReal
      ≤ ENNReal.ofReal (shortGeodesicKernel g hg r p y) ∧
    ENNReal.ofReal (shortGeodesicKernel g hg r p y) ≤
      (Metric.closedBall (0 : E) (r / 2) ∩
        (intrinsicFramedExp g hg p) ⁻¹' {y}).encard.toENNReal := by
  let F := intrinsicFramedExp (I := I) g hg p
  let w := shortGeodesicWeight (E := E) r
  have hF := (intrinsicFrame_smooth g hg p).continuous
  obtain ⟨hw, hsupport, hnonneg, hw0⟩ := shortGeodesicWeight_properties (E := E) hr
  have hlocal (s : ℝ) (hs : s < r) : IsLocalHomeomorphOn F (Metric.closedBall 0 s) := by
    intro z hz
    exact hloc.isLocalHomeomorphOn z (Metric.closedBall_subset_ball hs hz)
  have hfin (s : ℝ) (hs : s < r) := RicciFlow.Topology.finite_compact_fiber hF
    (isCompact_closedBall (0 : E) s) (hlocal s hs) y
  have hcompact : HasCompactSupport w :=
    (isCompact_closedBall (0 : E) (r / 2)).of_isClosed_subset (isClosed_tsupport w) hsupport
  have hsum := RicciFlow.Analysis.Integration.summable_fiber_of_compact_support
    hF hcompact (fun z hz => hlocal (r / 2) (by linarith) z (hsupport hz)) y
  constructor
  · apply RicciFlow.Analysis.Integration.count_le_ofReal_fiber_sum F w y
      (hfin (r / 4) (by linarith)) hsum (fun z _ => (hnonneg z).1)
    intro z hz _
    have hz' : ‖z‖ ≤ r / 4 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have he : w z = 1 := by
      apply smoothRelativeProfile_eq_one
      apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
      nlinarith [norm_nonneg z, sq_nonneg (r / 4 - ‖z‖)]
    exact he.ge
  · have hu := RicciFlow.Analysis.Integration.ofReal_fiber_sum_le_count F w y
      (C := 1) (hfin (r / 2) (by linarith))
      (fun z _ hz => hsupport (subset_closure hz)) (fun z _ _ => (hnonneg z).2)
    simpa only [ENNReal.ofReal_one, mul_one, F, w, shortGeodesicKernel] using hu

/-- One exponential metric bound gives positive lower and finite upper bounds
for the actual kernel mass, uniform over every base point. -/
theorem exists_uniform_shortGeodesicKernel_mass_bounds
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) {r : ℝ} (hr : 0 < r)
    (hmetric : ∀ p : M, ∀ z ∈ Metric.ball (0 : E) r, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ intrinsicFrameMetric g hg p z v v ∧
        intrinsicFrameMetric g hg p z v v ≤ 2 * ‖v‖ ^ 2)
    (hloc : ∀ p : M, IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hg p) (Metric.ball (0 : E) r)) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧ ∀ p : M,
      m ≤ ∫ y, shortGeodesicKernel g hg r p y
        ∂riemannianVolumeMeasure (I := I) (M := M) g ∧
      (∫ y, shortGeodesicKernel g hg r p y
        ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤ C := by
  obtain ⟨a, b, ha, hb, hdensity⟩ :=
    RicciFlow.Analysis.Integration.exists_uniform_paramDensity_bounds_of_metric_bounds g hg
  let l := ENNReal.ofReal a * modelHaar (E := E) (Metric.closedBall 0 (r / 4))
  let u := ENNReal.ofReal b * modelHaar (E := E) (Metric.closedBall 0 (r / 2))
  have hlpos : 0 < l := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ha).ne'
    (Metric.measure_closedBall_pos (modelHaar (E := E)) _ (by positivity)).ne'
  have hupos : 0 < u := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hb).ne'
    (Metric.measure_closedBall_pos (modelHaar (E := E)) _ (by positivity)).ne'
  have hlfin : l ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  have hufin : u ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  refine ⟨l.toReal, u.toReal, ENNReal.toReal_pos hlpos.ne' hlfin,
    ENNReal.toReal_pos hupos.ne' hufin, fun p => ?_⟩
  let F := intrinsicFramedExp (I := I) g hg p
  have hcount (s : ℝ) (hs : s < r) :=
    RicciFlow.Analysis.Integration.lintegral_count_bounds_of_paramDensity_bounds g
      ((intrinsicFrame_smooth g hg p).of_le (by simp))
      (K := Metric.closedBall (0 : E) s) measurableSet_closedBall
      (fun z hz => (hloc p).isLocalHomeomorphOn z (Metric.closedBall_subset_ball hs hz))
      (fun z hz => hdensity F z (by
        intro v
        exact hmetric p z (Metric.closedBall_subset_ball hs hz) v))
  have hprop := shortGeodesicKernel_target_properties g hg hr p (hloc p)
  have hint := hprop.2.2.2.2.2.1
  have hnn := hprop.2.2.1
  have he := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)
  have hlo : l ≤ ENNReal.ofReal (∫ y, shortGeodesicKernel g hg r p y
      ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [he]
    exact (hcount (r / 4) (by linarith)).1.trans
      (lintegral_mono (fun y => (shortGeodesicKernel_count_bounds g hg hr p (hloc p) y).1))
  have hup : ENNReal.ofReal (∫ y, shortGeodesicKernel g hg r p y
      ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤ u := by
    rw [he]
    exact (lintegral_mono (fun y =>
      (shortGeodesicKernel_count_bounds g hg hr p (hloc p) y).2)).trans
      (hcount (r / 2) (by linarith)).2
  have hn : 0 ≤ ∫ y, shortGeodesicKernel g hg r p y
      ∂riemannianVolumeMeasure (I := I) (M := M) g := integral_nonneg hnn
  exact ⟨by simpa only [ENNReal.toReal_ofReal hn] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlo,
    by simpa only [ENNReal.toReal_ofReal hn] using ENNReal.toReal_mono hufin hup⟩

end RicciFlow.Geometry.Exponential
