/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.NormalBallVolume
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

/-- A retained actual normal tube gives one global polynomial ball-volume
bound over any compact set of terminal parameters with a common total-volume bound. -/
theorem NormalChartTube.exists_uniform_ball_volume_bound [CompactSpace M]
    {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {C : Set (ℝ × M)}
    (hC : IsCompact C) (hCT : C ⊆ T.base) {V : ℝ} (hV : 0 ≤ V)
    (hvol : ∀ p ∈ C, (riemannianVolumeMeasure I M (g p.1) univ).toReal ≤ V) :
    ∃ B ≥ 0, ∀ p ∈ C, ∀ r : ℝ, 0 < r →
      riemannianVolumeMeasure I M (g p.1) (riemannianBallOf (g p.1) p.2 r) ≤
        ENNReal.ofReal (B * r ^ Module.finrank ℝ E) := by
  let r₀ := T.radius / 2
  have hr₀ : 0 < r₀ := half_pos T.radius_pos
  have hrT : r₀ < T.radius := half_lt_self T.radius_pos
  let D (p : ℝ × M) := normalCoordinateDensity b (coordinateMetricFrame g α) g p
  have hDc (p : ℝ × M) (hp : p ∈ C) : ContinuousOn (D p) (Metric.ball 0 T.radius) :=
    T.smooth_density.continuousOn.comp (f := fun v : E => (p, v))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hv => ⟨hCT hp, hv⟩)
  obtain ⟨B, hB⟩ := (hC.prod (isCompact_closedBall (0 : E) r₀)).exists_bound_of_continuousOn
    (T.smooth_density.continuousOn.mono
      (fun _ hq => ⟨hCT hq.1, Metric.closedBall_subset_ball hrT hq.2⟩))
  let C₀ := max B 0 * volume.real (Metric.closedBall (0 : E) 1)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg
  let C₁ := V / r₀ ^ Module.finrank ℝ E
  have hC₁ : 0 ≤ C₁ := div_nonneg hV (pow_nonneg hr₀.le _)
  refine ⟨max C₀ C₁, hC₀.trans (le_max_left _ _), ?_⟩
  intro p hp r hr
  let μ := riemannianVolumeMeasure I M (g p.1)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g p.1)
  have hfin : μ (riemannianBallOf (g p.1) p.2 r) ≠ ⊤ := measure_ne_top _ _
  apply (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (mul_nonneg (hC₀.trans (le_max_left _ _)) (pow_nonneg hr.le _))]
  by_cases hrr : r ≤ r₀
  · have hir : IntegrableOn (D p) (Metric.closedBall 0 r) :=
      ((hDc p hp).mono (Metric.closedBall_subset_ball (hrr.trans_lt hrT))).integrableOn_compact
        (isCompact_closedBall _ _)
    have hi : (∫ v in Metric.closedBall (0 : E) r, D p v) ≤
        max B 0 * volume.real (Metric.closedBall (0 : E) r) := by
      calc
        _ ≤ ∫ _v in Metric.closedBall (0 : E) r, max B 0 := by
          apply setIntegral_mono_on hir
            (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
            measurableSet_closedBall
          intro v hv
          exact (le_abs_self (D p v)).trans ((hB (p, v)
            ⟨hp, Metric.closedBall_subset_closedBall hrr hv⟩).trans
            (le_max_left _ _))
        _ = _ := by simp [integral_const, mul_comm]
    calc
      (μ (riemannianBallOf (g p.1) p.2 r)).toReal ≤
          (μ (riemannianClosedBallOf (g p.1) p.2 r)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun _ hy =>
          show riemannianEDistOf (g p.1) p.2 _ ≤
          ENNReal.ofReal r from le_of_lt hy))
      _ = ∫ v in Metric.closedBall (0 : E) r, D p v :=
        NormalChartTube.closedBall_volume_eq_integral T (hCT hp) hr.le (hrr.trans_lt hrT)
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
      _ ≤ V := hvol p hp
      _ = C₁ * r₀ ^ Module.finrank ℝ E := by
        dsimp only [C₁]
        exact (div_mul_cancel₀ _ (ne_of_gt (pow_pos hr₀ _))).symm
      _ ≤ C₁ * r ^ Module.finrank ℝ E := mul_le_mul_of_nonneg_left hpow hC₁
      _ ≤ max C₀ C₁ * r ^ Module.finrank ℝ E :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.le _)

end DifferentialGeometry.Integral.Measure
