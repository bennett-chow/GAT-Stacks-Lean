/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Physical local intrinsic-ball volume

A positive smooth metric gives a center-dependent polynomial lower bound without
completeness or a global volume hypothesis.
-/
noncomputable section
open Set Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem compact_chart_image_volume_lower
    (g : SmoothRiemannianMetric I M) (p : M) {K S : Set E} {j : ℝ}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I p).target)
    (hSK : S ⊆ K) (hS : MeasurableSet S)
    (hj : ∀ z ∈ S, j ≤ chartDensityOnE g p z) :
    ENNReal.ofReal j * modelHaar (E := E) S ≤
      riemannianVolumeMeasure I M g ((extChartAt I p).symm '' K) := by
  classical
  let A := (extChartAt I p).symm '' K
  have hA : IsCompact A :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I) p).mono hKT)
  have hAs : A ⊆ (chartAt H p).source := by
    rintro x ⟨z, hz, rfl⟩
    rw [← extChartAt_source_eq_chartAt_source (I := I)]
    exact (extChartAt I p).map_target (hKT hz)
  have hvol : riemannianVolumeMeasure I M g A = chartLocalMeasure g p A := by
    have h := congrArg (fun mu : MeasureTheory.Measure M => mu univ)
      (riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g p hA hAs)
    simpa only [MeasureTheory.Measure.restrict_apply_univ] using h
  rw [show (extChartAt I p).symm '' K = A from rfl, hvol]
  have hformula := chartLocalMeasure_lintegral g p
    (measurable_const.indicator hA.measurableSet : Measurable (A.indicator (fun _ => (1 : ℝ≥0∞))))
  rw [lintegral_indicator hA.measurableSet, setLIntegral_const, one_mul] at hformula
  rw [hformula]
  calc
    _ = ∫⁻ z in S, ENNReal.ofReal j ∂modelHaar (E := E) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in S, ENNReal.ofReal (chartDensity g p ((extChartAt I p).symm z)) *
        A.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I p).symm z)
          ∂modelHaar (E := E) := by
      apply setLIntegral_mono' hS
      intro z hz
      rw [indicator_of_mem (mem_image_of_mem _ (hSK hz)), mul_one]
      exact ENNReal.ofReal_le_ofReal (hj z hz)
    _ ≤ _ := lintegral_mono_set (hSK.trans hKT)

/-- Every regular center has a positive polynomial physical intrinsic-ball volume
bound. The smooth manifold may be incomplete and the model may have dimension zero. -/
theorem exists_pos_local_intrinsic_ball_volume_lower
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ENNReal.ofReal (c * r ^ Module.finrank ℝ E) ≤
          riemannianVolumeMeasure I M g
            {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  obtain ⟨C, hC, R, hR, hdist⟩ := Riemannian.chart_symm_edist_le (I := I) p
  let z₀ := extChartAt I p p
  have hzT : z₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source (mem_extChartAt_source (I := I) p)
  have hleft : (extChartAt I p).symm z₀ = p :=
    (extChartAt I p).left_inv (mem_extChartAt_source (I := I) p)
  have hdpos : 0 < chartDensityOnE g p z₀ := by
    rw [chartDensityOnE, hleft]
    apply chartDensity_pos g p
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact mem_chart_source H p
  let j := chartDensityOnE g p z₀ / 2
  have hj : 0 < j := by dsimp [j]; positivity
  have hdcont : ContinuousAt (chartDensityOnE g p) z₀ :=
    (chartDensityOnE_contDiffOn g p).continuousOn.continuousAt
      ((isOpen_extChartAt_target p).mem_nhds hzT)
  have hnhds : ((extChartAt I p).target ∩ {z | j < chartDensityOnE g p z}) ∩
      Metric.ball z₀ R ∈ 𝓝 z₀ :=
    inter_mem (inter_mem ((isOpen_extChartAt_target p).mem_nhds hzT)
      (hdcont.preimage_mem_nhds (Ioi_mem_nhds (by dsimp [j]; linarith))))
      (Metric.ball_mem_nhds z₀ hR)
  obtain ⟨rho, hrho, hsmall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
  have hCr : 0 < (C : ℝ) := hC
  let v := (modelHaar (E := E) (Metric.ball (0 : E) 1)).toReal
  have hvfinite : modelHaar (E := E) (Metric.ball (0 : E) 1) ≠ (⊤ : ℝ≥0∞) := measure_ball_ne_top
  have hv : 0 < v := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos (modelHaar (E := E)) (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    hvfinite
  let c := j * v / (2 * (C : ℝ)) ^ Module.finrank ℝ E
  let r₀ := min 1 (2 * (C : ℝ) * rho)
  refine ⟨c, r₀, by dsimp [c]; positivity, by dsimp [r₀]; positivity,
    min_le_left _ _, ?_⟩
  intro r hr hrr
  let s := r / (2 * (C : ℝ))
  have hs : 0 < s := by dsimp [s]; positivity
  have hsR : s ≤ rho := (div_le_iff₀ (by positivity)).mpr
    (by have h := hrr.trans (min_le_right _ _); nlinarith)
  have hKT : Metric.closedBall z₀ s ⊆ (extChartAt I p).target :=
    fun z hz => (hsmall (Metric.closedBall_subset_closedBall hsR hz)).1.1
  have hKball : (extChartAt I p).symm '' Metric.closedBall z₀ s ⊆
      {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} := by
    rintro q ⟨z, hz, rfl⟩
    have hza := hsmall (Metric.closedBall_subset_closedBall hsR hz)
    have hzrange : z ∈ range I := by rw [I.range_eq_univ]; trivial
    have hz0range : z₀ ∈ range I := by rw [I.range_eq_univ]; trivial
    have hh := hdist z₀ ⟨Metric.mem_ball_self hR, hz0range⟩ z ⟨hza.2, hzrange⟩
    rw [hleft] at hh
    change riemannianEDistOf g p ((extChartAt I p).symm z) ≤ _ at hh
    apply hh.trans_lt
    have hsz : dist z₀ z ≤ s := by simpa only [Metric.mem_closedBall, dist_comm] using hz
    have hprod : (C : ℝ) * s = r / 2 := by dsimp [s]; field_simp
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr
      ((mul_le_mul_of_nonneg_left hsz C.coe_nonneg).trans_lt (by rw [hprod]; linarith))
  have hlocal := compact_chart_image_volume_lower g p (isCompact_closedBall z₀ s)
    hKT Metric.ball_subset_closedBall Metric.isOpen_ball.measurableSet
    (fun z hz => (hsmall (Metric.closedBall_subset_closedBall hsR
      (Metric.ball_subset_closedBall hz))).1.2.le)
  have hscale : ENNReal.ofReal (c * r ^ Module.finrank ℝ E) =
      ENNReal.ofReal j * modelHaar (E := E) (Metric.ball z₀ s) := by
    rw [MeasureTheory.Measure.addHaar_ball_of_pos _ _ hs,
      ← ENNReal.ofReal_toReal hvfinite, ← ENNReal.ofReal_mul (pow_nonneg hs.le _),
      ← ENNReal.ofReal_mul hj.le]
    congr 1
    dsimp [c, s, v]
    rw [div_pow]
    ring
  rw [hscale]
  exact hlocal.trans (measure_mono hKball)

end DifferentialGeometry.Geometry.Measure
