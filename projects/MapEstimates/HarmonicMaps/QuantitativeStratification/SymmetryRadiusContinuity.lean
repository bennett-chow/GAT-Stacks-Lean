/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Symmetry
import HarmonicMaps.MeasureTheory.BallIntegral

/-!
# Continuity of the actual symmetry score in radius

Positive Euclidean spheres are null, so the score for one
fixed plane is continuous on every admissible positive radius interval.
Strict quantitative symmetry therefore persists at a slightly larger radius.
This uses no stationarity, compactness of planes, or endpoint witness choice.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem continuousOn_ball_integral {f : E → ℝ} {a : E} {R : ℝ}
    (hf : IntegrableOn f (Metric.ball a R)) :
    ContinuousOn (fun r : ℝ => ∫ y in Metric.ball a r, f y) (Ioc 0 R) := by
  have hc : ContinuousOn (fun r : ℝ =>
      ∫ y in Metric.ball a r, f y ∂volume.restrict (Metric.ball a R)) (Ioc 0 R) := by
    intro r hr
    apply (hf.continuousAt_integral_ball a ?_).continuousWithinAt
    rw [Measure.restrict_apply Metric.isClosed_sphere.measurableSet]
    exact measure_mono_null inter_subset_left
      (Measure.addHaar_sphere_of_ne_zero volume a hr.1.ne')
  apply hc.congr
  intro r hr
  dsimp only
  rw [Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.mpr (Metric.ball_subset_ball hr.2)]

/-- The score of one fixed plane is continuous at every admissible positive
radius, including from below at the outer radius. -/
theorem continuousOn_weakSymmetryEnergy_radius
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (L : Submodule ℝ E) (a : E) {R : ℝ} (hball : Metric.ball a R ⊆ Ω) :
    ContinuousOn (weakSymmetryEnergy hu L a) (Ioc 0 R) := by
  have hiP : IntegrableOn (fun y =>
      ‖weakDifferential hu y (Lᗮ.starProjection (y - a))‖ ^ 2) (Metric.ball a R) :=
    (memLp_weakDifferential_apply_linear_sub_on_ball hu a hball
      Lᗮ.starProjection).norm.integrable_sq
  have hiT := (integrable_weakTangentialEnergyDensity hu L).mono_set hball
  have hT := continuousOn_ball_integral hiT
  have hP := continuousOn_ball_integral hiP
  have hV : 0 < volume.real (Metric.ball (0 : E) 1) := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 1)).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  have hc : ContinuousOn (fun r : ℝ =>
      (r ^ 2 * (∫ y in Metric.ball a r, weakTangentialEnergyDensity hu L y) +
        ∫ y in Metric.ball a r, ‖weakDifferential hu y (Lᗮ.starProjection (y - a))‖ ^ 2) /
      (r ^ d * volume.real (Metric.ball (0 : E) 1))) (Ioc 0 R) := by
    apply (((continuousOn_id.pow 2).mul hT).add hP).div
      ((continuousOn_id.pow d).mul continuousOn_const)
    intro r hr
    exact mul_ne_zero (pow_ne_zero d hr.1.ne') hV.ne'
  apply hc.congr
  intro r hr
  have hvol : volume.real (Metric.ball a r) =
      r ^ d * volume.real (Metric.ball (0 : E) 1) := by
    simp only [measureReal_def, Measure.addHaar_ball_of_pos volume a hr.1,
      ENNReal.toReal_mul, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (pow_nonneg hr.1.le d)]
  have ht := hiT.mono_set (Metric.ball_subset_ball hr.2)
  have hp := hiP.mono_set (Metric.ball_subset_ball hr.2)
  rw [weakSymmetryEnergy, setAverage_eq,
    integral_add (ht.const_mul (r ^ 2)) hp, integral_const_mul, hvol, smul_eq_mul]
  ring

/-- Strict symmetry persists at a slightly larger admissible radius. The
same plane proves both symmetry statements, with no tolerance increase. -/
theorem IsQuantitativelySymmetric.exists_larger_radius
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    {k : ℕ} {ε r R : ℝ} {a : E}
    (hsym : IsQuantitativelySymmetric hu k ε a r)
    (hrR : r < R) (hball : Metric.ball a R ⊆ Ω) :
    ∃ q ∈ Ioo r R, IsQuantitativelySymmetric hu k ε a q := by
  obtain ⟨hr, _, L, hL, hs⟩ := hsym
  have hc := (continuousOn_weakSymmetryEnergy_radius hu L a hball r
    ⟨hr, hrR.le⟩).continuousAt (Ioc_mem_nhds hr hrR)
  have he : {q : ℝ | weakSymmetryEnergy hu L a q < ε} ∈ 𝓝 r :=
    hc.eventually (gt_mem_nhds hs)
  obtain ⟨l, v, hlv, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨q, hrq, hq⟩ := exists_between (lt_min hlv.2 hrR)
  refine ⟨q, ⟨hrq, hq.trans_le (min_le_right _ _)⟩, hr.trans hrq,
    (Metric.ball_subset_ball (hq.le.trans (min_le_right _ _))).trans hball, L, hL, ?_⟩
  exact hsub ⟨hlv.1.trans hrq, hq.trans_le (min_le_left _ _)⟩

end DeGiorgi
