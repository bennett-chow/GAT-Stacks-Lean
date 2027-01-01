/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.BookAVR
import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianMass
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean

/-! # Gaussian volume growth and the MSM 293 bounded-scalar alternative -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [ConnectedSpace M] in
/-- On the normalized Gaussian the ratio equals the Euclidean unit-ball volume. -/
theorem gaussian_ball_volume_ratio (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) (hG : isGaussianGradientRicciSoliton (E := E) g f 1)
    (o : M) : BallVolumeRatioLimit g o (volume.real (Metric.ball (0 : E) 1)) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hdim]; decide)
  obtain ⟨e, he, _⟩ :=
    isGaussianGradientRicciSoliton_exists_isometry_of_hamiltonNormalized hG (fun x => by
      simpa only [one_mul, Operator.normGradSqFun_def] using hn.2.2 x)
  have hb (r : ℝ) (hr : 0 < r) :
      riemannianBallOf g o r = e ⁻¹' Metric.ball (e o) r := by
    ext x
    change riemannianEDistOf g o x < ENNReal.ofReal r ↔ dist (e x) (e o) < r
    rw [← he, riemannianEDistOf_pullbackMetricCross]
    change riemannianEDistOf (standardEuclideanMetric E) _ _ < _ ↔ _
    rw [riemannianEDistOf_standardEuclideanMetric, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr,
      dist_comm]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [hb r hr, ← he, riemannianVolumeMeasure_pullback_cross,
    riemannianVolumeMeasure_euclideanMetric,
    Measure.map_apply e.symm.contMDiff.continuous.measurable
      (e.contMDiff.continuous.measurable measurableSet_ball)]
  have hset : e.symm ⁻¹' (e ⁻¹' Metric.ball (e o) r) = Metric.ball (e o) r := by
    ext y
    simp
  rw [hset, Measure.addHaar_ball volume _ hr.le, hdim, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  change _ = r^4 * _ / r^4
  field_simp
  rfl

/-- No normalized four-dimensional zero-AVR shrinker is flat. -/
theorem nonflat_of_zero_avr (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {o : M} (hzero : BallVolumeRatioLimit g o 0) :
    ¬ (∀ x, metricRm04At g x = 0) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  intro hflat
  have hG := (normalizedGradientRicciSoliton_isGaussian_iff_metricRm04At_eq_zero hn).2 hflat
  have heq := tendsto_nhds_unique (gaussian_ball_volume_ratio hn hdim hG o) hzero
  have hp : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
      (measure_ball_lt_top.ne)
  exact hp.ne' heq

/-- Under the bounded-scalar hypothesis of MSM 293, its Proposition 2.18 alone
gives the uniform gap on the zero-AVR branch. -/
theorem uniform_scalar_lower_bound_of_MSM293 (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) (hnc : ¬ IsCompact (univ : Set M))
    (hbdd : BddAbove (range (metricScalarAt g))) (hbook : MSM293ScalarDecayPositiveAVRStatement g f)
    {o : M} (hzero : BallVolumeRatioLimit g o 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ metricScalarAt g x := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  exact scalar_lower_bound_of_zero_avr_bounded_scalar hn hdim hnc hbdd hbook
    (nonflat_of_zero_avr hn hdim hzero) hzero

end RicciFlow.VolumeDichotomy
