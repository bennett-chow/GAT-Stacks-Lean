/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Cutoff.SmoothRelativeProfile
import Mathlib.Analysis.InnerProductSpace.Calculus
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import RicciFlow.Analysis.Manifold.CompactBranchPushforward
import RicciFlow.Analysis.Integration.FiberSum.CompactSupport
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.LocalJacobi
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.ClosedBallImage

/-! # A compact smooth kernel summing all short geodesics -/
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

/-- A fixed radial profile, equal to one near zero and supported strictly inside
radius `r`. Its definition is invariant under orthogonal changes of frame. -/
def shortGeodesicWeight (r : ℝ) (z : E) : ℝ :=
  smoothRelativeProfile (8 * ‖z‖ ^ 2 / r ^ 2)

/-- Smoothness, compact support control and normalization of the actual weight. -/
theorem shortGeodesicWeight_properties {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (shortGeodesicWeight (E := E) r) ∧
    tsupport (shortGeodesicWeight (E := E) r) ⊆ Metric.closedBall 0 (r / 2) ∧
    (∀ z : E, shortGeodesicWeight r z ∈ Icc (0 : ℝ) 1) ∧
    shortGeodesicWeight r (0 : E) = 1 := by
  have hs : Function.support (shortGeodesicWeight (E := E) r) ⊆
      Metric.closedBall 0 (r / 2) := by
    intro z hz
    by_contra h
    have hnorm : r / 2 < ‖z‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using h
    have harg : 2 ≤ 8 * ‖z‖ ^ 2 / r ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
      nlinarith [sq_nonneg (‖z‖ - r / 2)]
    exact hz (smoothRelativeProfile_eq_zero harg)
  refine ⟨smoothRelativeProfile_contDiff.comp
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _),
    closure_minimal hs Metric.isClosed_closedBall, fun z => smoothRelativeProfile_mem_Icc _, ?_⟩
  exact smoothRelativeProfile_eq_one (by simp)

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

/-- Sum the radial weight over every exponential preimage. No distinguished
minimizing branch or positive injectivity radius is used. -/
def shortGeodesicKernel (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g)
    (r : ℝ) (p y : M) : ℝ :=
  ∑' z : (intrinsicFramedExp g hg p) ⁻¹' {y}, shortGeodesicWeight r (z : E)

/-- A local diffeomorphism on the short-vector ball is enough for all target
properties of the actual kernel. This form permits one common radius to be
retained through further geometric estimates. -/
theorem shortGeodesicKernel_target_properties
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) {r : ℝ} (hr : 0 < r)
    (p : M) (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hg p) (Metric.ball (0 : E) r)) :
      ContMDiff I 𝓘(ℝ) ∞ (shortGeodesicKernel g hg r p) ∧
      HasCompactSupport (shortGeodesicKernel g hg r p) ∧
      (∀ y, 0 ≤ shortGeodesicKernel g hg r p y) ∧
      1 ≤ shortGeodesicKernel g hg r p p ∧
      (∀ y, shortGeodesicKernel g hg r p y ≠ 0 →
        riemannianEDist I p y ≤ ENNReal.ofReal (r / 2)) ∧
      Integrable (shortGeodesicKernel g hg r p)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      0 < ∫ y, shortGeodesicKernel g hg r p y
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let F := intrinsicFramedExp (I := I) g hg p
  let w := shortGeodesicWeight (E := E) r
  have hF : ContMDiff 𝓘(ℝ, E) I ∞ F := intrinsicFrame_smooth g hg p
  obtain ⟨hw, hsupport, hnonneg, hw0⟩ := shortGeodesicWeight_properties (E := E) hr
  have hcompact : HasCompactSupport w :=
    (isCompact_closedBall (0 : E) (r / 2)).of_isClosed_subset (isClosed_tsupport w) hsupport
  have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ F (tsupport w) := by
    intro z
    exact hloc ⟨z,
      (Metric.closedBall_subset_ball (by linarith : r / 2 < r))
      (hsupport z.property)⟩
  have hKsmooth := RicciFlow.Analysis.Manifold.contMDiff_fiber_sum_of_compact_support
    F hF.continuous w hw.contMDiff hcompact hlocal
  have hKcompact := RicciFlow.Analysis.Integration.hasCompactSupport_fiber_sum
    hF.continuous hcompact
  have hKnonneg (y : M) : 0 ≤ shortGeodesicKernel g hg r p y :=
    tsum_nonneg (fun z => (hnonneg z).1)
  have hdiag : 1 ≤ shortGeodesicKernel g hg r p p := by
    have hle := RicciFlow.Analysis.Integration.le_fiber_sum_of_compact_support
      hF.continuous hcompact hlocal.isLocalHomeomorphOn (fun z => (hnonneg z).1) (0 : E)
    have hzero : F 0 = p := intrinsicFrame_zero g hg p
    change shortGeodesicWeight r 0 ≤ ∑' z : F ⁻¹' {F 0}, w z at hle
    rw [hzero, hw0] at hle
    exact hle
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : (riemannianVolumeMeasure (I := I) (M := M) g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  refine ⟨hKsmooth, hKcompact, hKnonneg, hdiag, ?_,
    hKsmooth.continuous.integrable_of_hasCompactSupport hKcompact,
    hKsmooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hKcompact
      hKnonneg (ne_of_gt (lt_of_lt_of_le zero_lt_one hdiag))⟩
  intro y hy
  have hex : ∃ z : F ⁻¹' {y}, w z ≠ 0 := by
    by_contra h
    apply hy
    simp only [not_exists, not_not] at h
    change (∑' z : F ⁻¹' {y}, w z) = 0
    simp only [h, tsum_zero]
  obtain ⟨z, hz⟩ := hex
  have hmem : y ∈ F '' Metric.closedBall (0 : E) (r / 2) :=
    ⟨z, hsupport (subset_closure hz), z.property⟩
  rw [intrinsicFramedExp_image_closedBall g hg p (by positivity)] at hmem
  exact hmem


/-- Bounded curvature supplies one radius for a smooth, compactly supported,
nonnegative actual short-geodesic kernel at every base point. The diagonal
value is at least one, even when several short geodesics have the same endpoint. -/
theorem exists_shortGeodesicKernel_target_properties
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) {B : ℝ} (hB : 0 ≤ B)
    (hRm : ∀ y : M, Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
      (DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) g y)) ≤ B) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ p : M,
      ContMDiff I 𝓘(ℝ) ∞ (shortGeodesicKernel g hg r p) ∧
      HasCompactSupport (shortGeodesicKernel g hg r p) ∧
      (∀ y, 0 ≤ shortGeodesicKernel g hg r p y) ∧
      1 ≤ shortGeodesicKernel g hg r p p ∧
      (∀ y, shortGeodesicKernel g hg r p y ≠ 0 →
        riemannianEDist I p y ≤ ENNReal.ofReal (r / 2)) ∧
      Integrable (shortGeodesicKernel g hg r p)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      0 < ∫ y, shortGeodesicKernel g hg r p y
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  obtain ⟨r, hr, hr1, hcontrol⟩ :=
    exists_uniform_local_intrFrame_control (I := I) g hg (R := 1) (by norm_num) hB
  refine ⟨r, hr, hr1, fun p => ?_⟩
  exact shortGeodesicKernel_target_properties g hg hr p
    (hcontrol p (fun y _ => hRm y)).2.2.2

end RicciFlow.Geometry.Exponential
