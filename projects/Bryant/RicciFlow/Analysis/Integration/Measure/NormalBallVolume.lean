/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.NormalCoordinates
import RicciFlow.Geometry.Metric.Family.NormalChartTube
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-!
# Actual normal-coordinate ball volumes

The retained normal chart gives the actual volume of a smaller closed metric
ball. On a compact manifold this implies polynomial volume growth at the fixed
pole for every radius, with no curvature assumption.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual smaller closed-ball volume is the integral of the canonical
normal Gram density. The boundary is retained; no sphere-null input is used. -/
theorem NormalChartTube.closedBall_volume_eq_integral
    {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {p : ℝ × M} (hp : p ∈ T.base)
    {R : ℝ} (hR : 0 ≤ R) (hRr : R < T.radius) :
    (riemannianVolumeMeasure I M (g p.1) (riemannianClosedBallOf (g p.1) p.2 R)).toReal =
      ∫ v in Metric.closedBall (0 : E) R,
        normalCoordinateDensity b (coordinateMetricFrame g α) g p v := by
  let Y (v : E) := expMap (g p.1) p.2
    (orthonormalFrameVector b (coordinateMetricFrame g α) p v)
  let S := riemannianClosedBallOf (g p.1) p.2 R
  let K := Metric.closedBall (0 : E) R
  obtain ⟨Ψ, hsrc, htgt, hY⟩ := T.slice p hp
  have him : Y '' K = S := normalCoordinate_image_closedBall b
    (coordinateMetricFrame g α) g p hR hRr Ψ hsrc htgt hY (T.radial_distance p hp)
  have hs : MeasurableSet S := (isClosed_riemannianClosedBallOf (g p.1) p.2 R).measurableSet
  have hsm : ContMDiffOn 𝓘(ℝ, E) I 1 Y (Metric.ball 0 T.radius) := by
    have h := Ψ.contMDiffOn_toFun.of_le
      (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by decide)
    rwa [hsrc, hY] at h
  have hinj : InjOn Y K := by
    have h := Ψ.toPartialEquiv.injOn
    change InjOn Ψ.toFun Ψ.source at h
    rw [hsrc, hY] at h
    exact h.mono (Metric.closedBall_subset_ball hRr)
  have hf : ContinuousOn (S.indicator (fun _ : M => (1 : ℝ))) (Y '' K) := by
    apply (continuousOn_const (c := (1 : ℝ))).congr
    intro y hy
    exact Set.indicator_of_mem (him ▸ hy) _
  have he := (actual_normal_integral b (coordinateMetricFrame g α) g p p.1
    (isCompact_closedBall _ _) (Metric.closedBall_subset_ball hRr) hsm hinj
    (S.indicator (fun _ : M => (1 : ℝ))) hf (by
      intro y hy
      exact Set.indicator_of_notMem (fun h => hy (him.symm ▸ h)) _)).2.2
  rw [integral_indicator hs] at he
  simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one] at he
  refine he.trans (setIntegral_congr_fun measurableSet_closedBall (fun v hv => ?_))
  rw [riemannianVolumeDensity_self, mul_one,
    Set.indicator_of_mem (him ▸ mem_image_of_mem Y hv), mul_one]

/-- A retained actual normal tube gives a global polynomial upper volume bound
at its fixed pole on a compact manifold. The constant also covers large radii. -/
theorem NormalChartTube.exists_ball_volume_bound [CompactSpace M]
    {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {p : ℝ × M} (hp : p ∈ T.base) :
    ∃ C ≥ 0, ∀ r : ℝ, 0 < r →
      riemannianVolumeMeasure I M (g p.1) (riemannianBallOf (g p.1) p.2 r) ≤
        ENNReal.ofReal (C * r ^ Module.finrank ℝ E) := by
  let μ := riemannianVolumeMeasure I M (g p.1)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g p.1)
  let r₀ := T.radius / 2
  have hr₀ : 0 < r₀ := half_pos T.radius_pos
  have hrT : r₀ < T.radius := half_lt_self T.radius_pos
  let D := normalCoordinateDensity b (coordinateMetricFrame g α) g p
  have hDc : ContinuousOn D (Metric.ball 0 T.radius) :=
    T.smooth_density.continuousOn.comp (f := fun v : E => (p, v))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hv => ⟨hp, hv⟩)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) r₀).exists_bound_of_continuousOn
    (hDc.mono (Metric.closedBall_subset_ball hrT))
  let C₀ := max B 0 * volume.real (Metric.closedBall (0 : E) 1)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg
  let C₁ := (μ univ).toReal / r₀ ^ Module.finrank ℝ E
  have hC₁ : 0 ≤ C₁ := div_nonneg ENNReal.toReal_nonneg (pow_nonneg hr₀.le _)
  refine ⟨max C₀ C₁, hC₀.trans (le_max_left _ _), ?_⟩
  intro r hr
  have hfin : μ (riemannianBallOf (g p.1) p.2 r) ≠ ⊤ := measure_ne_top _ _
  apply (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (mul_nonneg (hC₀.trans (le_max_left _ _)) (pow_nonneg hr.le _))]
  by_cases hrr : r ≤ r₀
  · have hir : IntegrableOn D (Metric.closedBall 0 r) :=
      (hDc.mono (Metric.closedBall_subset_ball (hrr.trans_lt hrT))).integrableOn_compact
        (isCompact_closedBall _ _)
    have hi : (∫ v in Metric.closedBall (0 : E) r, D v) ≤
        max B 0 * volume.real (Metric.closedBall (0 : E) r) := by
      calc
        _ ≤ ∫ _v in Metric.closedBall (0 : E) r, max B 0 := by
          apply setIntegral_mono_on hir
            (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
            measurableSet_closedBall
          intro v hv
          exact (le_abs_self (D v)).trans ((hB v (Metric.closedBall_subset_closedBall hrr hv)).trans
            (le_max_left _ _))
        _ = _ := by simp [integral_const, mul_comm]
    calc
      (μ (riemannianBallOf (g p.1) p.2 r)).toReal ≤
          (μ (riemannianClosedBallOf (g p.1) p.2 r)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun _ hy =>
          show riemannianEDistOf (g p.1) p.2 _ ≤
          ENNReal.ofReal r from le_of_lt hy))
      _ = ∫ v in Metric.closedBall (0 : E) r, D v :=
        NormalChartTube.closedBall_volume_eq_integral T hp hr.le (hrr.trans_lt hrT)
      _ ≤ max B 0 * volume.real (Metric.closedBall (0 : E) r) := hi
      _ = C₀ * r ^ Module.finrank ℝ E := by
        rw [Measure.addHaar_real_closedBall' volume (0 : E) hr.le]
        dsimp only [C₀]
        ring
      _ ≤ max C₀ C₁ * r ^ Module.finrank ℝ E :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.le _)
  · have hpow : r₀ ^ Module.finrank ℝ E ≤ r ^ Module.finrank ℝ E :=
      pow_le_pow_left₀ hr₀.le (le_of_not_ge hrr) _
    calc
      (μ (riemannianBallOf (g p.1) p.2 r)).toReal ≤ (μ univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
      _ = C₁ * r₀ ^ Module.finrank ℝ E := by
        dsimp only [C₁]
        exact (div_mul_cancel₀ _ (ne_of_gt (pow_pos hr₀ _))).symm
      _ ≤ C₁ * r ^ Module.finrank ℝ E := mul_le_mul_of_nonneg_left hpow hC₁
      _ ≤ max C₀ C₁ * r ^ Module.finrank ℝ E :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.le _)

end DifferentialGeometry.Integral.Measure
