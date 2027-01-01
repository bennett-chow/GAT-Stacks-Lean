/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.ShortGeodesicKernelDerivativeMajorant
import RicciFlow.Geometry.Exponential.UniformShortGeodesicKernel

/-! # An actual uniformly controlled geometric averaging kernel -/
set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open RicciFlow.Analysis.Cutoff
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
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

/-- Local invertibility on one framed ball suffices for joint smoothness of the
actual kernel; the intrinsic inverse branches are constructed from the frames. -/
theorem contMDiff_shortGeodesicKernel_of_framed_local_diffeomorphs
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) {r : ℝ} (hr : 0 < r)
    (hloc : ∀ p : M, IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hg p) (Metric.ball (0 : E) r)) :
    ContMDiff (I.prod I) 𝓘(ℝ) ∞ (fun z : M × M => shortGeodesicKernel g hg r z.1 z.2) := by
  apply contMDiff_shortGeodesicKernel g hg hr
  intro p v hv
  let z : E := (normalFrame g p).symm v
  have hzv : normalFrame g p z = v := (normalFrame g p).apply_symm_apply v
  have hz : z ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right, ← normalFrame_sqrt g p z, hzv]
    exact hv
  obtain ⟨φ, hzφ, heq⟩ := hloc p ⟨z, hz⟩
  let B := framedInverseBranch g hg p φ heq
  refine ⟨B, ?_⟩
  rw [← hzv]
  exact ((framedInverseBranch_properties g hg p φ heq r).2.1 z).mpr hzφ

/-- A complete bounded-curvature metric supplies the actual smooth averaging
kernel, its uniform positive mass, and a positive integrable majorant for both
base-variable derivative orders. The construction includes dimension one. -/
theorem exists_uniform_geodesic_averaging_kernel
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hRm : ∀ y : M, Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
      (DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) g y)) ≤ B₀) :
    ∃ r m C D₁ D₂ : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < m ∧ 0 < C ∧ 0 ≤ D₁ ∧ 0 ≤ D₂ ∧
      ContMDiff (I.prod I) 𝓘(ℝ) ∞ (fun z : M × M => shortGeodesicKernel g hg r z.1 z.2) ∧
      ContMDiff (I.prod I) 𝓘(ℝ) ∞ (fun z : M × M => shortGeodesicKernel g hg (2 * r) z.1 z.2) ∧
      (∀ p : M,
        Integrable (shortGeodesicKernel g hg r p)
          (riemannianVolumeMeasure (I := I) (M := M) g) ∧
        m ≤ ∫ y, shortGeodesicKernel g hg r p y
          ∂riemannianVolumeMeasure (I := I) (M := M) g ∧
        (∫ y, shortGeodesicKernel g hg r p y
          ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤ C ∧
        Integrable (shortGeodesicKernel g hg (2 * r) p)
          (riemannianVolumeMeasure (I := I) (M := M) g) ∧
        (∫ y, shortGeodesicKernel g hg (2 * r) p y
          ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤ C ∧
        (∀ y, 0 ≤ shortGeodesicKernel g hg r p y) ∧
        (∀ y, 0 ≤ shortGeodesicKernel g hg (2 * r) p y) ∧
        (∀ y, shortGeodesicKernel g hg r p y ≠ 0 →
          riemannianEDist I p y ≤ ENNReal.ofReal (r / 2))) ∧
      ∀ (p y : M) (Y : TangentSpace I p),
        |mvfderiv I (fun x => shortGeodesicKernel g hg r x y) p Y| ≤
          D₁ * shortGeodesicKernel g hg (2 * r) p y * Real.sqrt (g.inner p Y Y) ∧
        |hessFun g (fun x => shortGeodesicKernel g hg r x y) p Y Y| ≤
          D₂ * shortGeodesicKernel g hg (2 * r) p y * g.inner p Y Y := by
  obtain ⟨R, hR, hR1, hsR, hcontrol⟩ := exists_uniform_smooth_short_geodesic_kernel g hg hB₀ hRm
  let r := R / 2
  have hr : 0 < r := by dsimp only [r]; positivity
  have h2r : 2 * r = R := by dsimp only [r]; ring
  have hrR : r ≤ R := by dsimp only [r]; linarith
  have hlR (p : M) := (hcontrol p).2.1
  have hlr : ∀ p : M, IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hg p) (Metric.ball (0 : E) r) := fun p z =>
    hlR p ⟨z, Metric.ball_subset_ball hrR z.property⟩
  have hmr (p : M) (z : E) (hz : z ∈ Metric.ball (0 : E) r) (v : E) :=
    (hcontrol p).1 z (Metric.ball_subset_ball hrR hz) v
  obtain ⟨m, C, hm, hC, hmass⟩ := exists_uniform_shortGeodesicKernel_mass_bounds g hg hr hmr hlr
  obtain ⟨mR, CR, _, hCR, hmassR⟩ := exists_uniform_shortGeodesicKernel_mass_bounds g hg hR
    (fun p => (hcontrol p).1) hlR
  let H₀ := 2 * Real.exp (max (Real.sqrt (Module.finrank ℝ E : ℝ) * B₀) 1)
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  obtain ⟨D₁, D₂, hD₁, hD₂, hderiv⟩ := shortGeodesicKernel_target_derivative_majorant g hg hr hH₀
    (by simpa only [h2r] using hlR)
    (fun p B u hu hlen Y => (hcontrol p).2.2 u (hlen.trans hrR) B hu Y)
  refine ⟨r, m, max C CR, D₁, D₂, hr, hrR.trans hR1, hm,
    hC.trans_le (le_max_left _ _), hD₁, hD₂,
    contMDiff_shortGeodesicKernel_of_framed_local_diffeomorphs g hg hr hlr,
    by simpa only [h2r] using hsR, ?_, ?_⟩
  · intro p
    have hp := shortGeodesicKernel_target_properties g hg hr p (hlr p)
    have hpR := shortGeodesicKernel_target_properties g hg hR p (hlR p)
    rw [h2r]
    exact ⟨hp.2.2.2.2.2.1, (hmass p).1, (hmass p).2.trans (le_max_left _ _),
      hpR.2.2.2.2.2.1, (hmassR p).2.trans (le_max_right _ _), hp.2.2.1, hpR.2.2.1,
      hp.2.2.2.2.1⟩
  · exact shortGeodesicKernel_base_bounds_of_target_bounds g hg r (2 * r) D₁ D₂ hderiv

end RicciFlow.Geometry.Exponential
