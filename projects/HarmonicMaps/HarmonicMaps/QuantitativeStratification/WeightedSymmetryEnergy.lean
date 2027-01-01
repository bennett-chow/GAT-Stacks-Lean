/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Symmetry

/-!
# Weighted tangent and radial bounds for the actual symmetry score

A free positive Young parameter gives tangent coefficient
2+β and radial coefficient 1+β⁻¹. It is useful when radial energy tends to zero:
the limiting score is bounded by twice the normalized tangential mass.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem norm_sub_sq_le_weighted {F : Type*} [NormedAddCommGroup F]
    (x y : F) {β : ℝ} (hβ : 0 < β) :
    ‖x - y‖ ^ 2 ≤ (1 + β) * ‖y‖ ^ 2 + (1 + β⁻¹) * ‖x‖ ^ 2 := by
  have ht := pow_le_pow_left₀ (norm_nonneg (x - y)) (norm_sub_le x y) 2
  have hy := two_mul_le_add_mul_sq (a := ‖y‖) (b := ‖x‖) hβ
  nlinarith only [ht, hy]

/-- The perpendicular-radial symmetry score admits a free Young parameter.
No stationarity or convergence is needed for this one-map estimate. -/
theorem weakSymmetryEnergy_le_weighted_tangential_add_radial
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (L : Submodule ℝ E) (a : E) {r β : ℝ} (hβ : 0 < β)
    (hball : Metric.ball a r ⊆ Ω) :
    weakSymmetryEnergy hu L a r ≤
      (2 + β) * r ^ 2 * (⨍ y in Metric.ball a r, weakTangentialEnergyDensity hu L y) +
      (1 + β⁻¹) * (⨍ y in Metric.ball a r, ‖weakDifferential hu y (y - a)‖ ^ 2) := by
  have ht := (integrable_weakTangentialEnergyDensity hu L).mono_set hball
  have hrint : IntegrableOn (fun y => ‖weakDifferential hu y (y - a)‖ ^ 2)
      (Metric.ball a r) := by
    simpa only [ContinuousLinearMap.id_apply] using!
      (memLp_weakDifferential_apply_linear_sub_on_ball
        hu a hball (ContinuousLinearMap.id ℝ E)).norm.integrable_sq
  have hpint := (memLp_weakDifferential_apply_linear_sub_on_ball
    hu a hball Lᗮ.starProjection).norm.integrable_sq
  have he : (⨍ y in Metric.ball a r,
      (2 + β) * r ^ 2 * weakTangentialEnergyDensity hu L y +
        (1 + β⁻¹) * ‖weakDifferential hu y (y - a)‖ ^ 2) =
      (2 + β) * r ^ 2 * (⨍ y in Metric.ball a r, weakTangentialEnergyDensity hu L y) +
        (1 + β⁻¹) * (⨍ y in Metric.ball a r, ‖weakDifferential hu y (y - a)‖ ^ 2) := by
    simpa only [Pi.add_apply, average_const_mul] using!
      average_add (ht.const_mul ((2 + β) * r ^ 2)) (hrint.const_mul (1 + β⁻¹))
  rw [← he]
  apply average_mono_ae ((ht.const_mul _).add hpint)
    ((ht.const_mul _).add (hrint.const_mul _))
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) measurableSet_ball] with y hy
  have hnorm : ‖y - a‖ ≤ r := (show ‖y - a‖ < r by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy).le
  have hproj := norm_weakDifferential_apply_sq_le_tangentialEnergyDensity
    hu L y (L.starProjection_apply_mem (y - a))
  have hpsq := pow_le_pow_left₀ (norm_nonneg (L.starProjection (y - a)))
    ((L.norm_starProjection_apply_le (y - a)).trans hnorm) 2
  have hbound : ‖weakDifferential hu y (L.starProjection (y - a))‖ ^ 2 ≤
      r ^ 2 * weakTangentialEnergyDensity hu L y :=
    hproj.trans (by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left hpsq (weakTangentialEnergyDensity_nonneg hu L y))
  have hperp : Lᗮ.starProjection (y - a) = (y - a) - L.starProjection (y - a) := by
    have hh := L.starProjection_add_starProjection_orthogonal (y - a)
    exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hh)
  have hweighted := norm_sub_sq_le_weighted (weakDifferential hu y (y - a))
    (weakDifferential hu y (L.starProjection (y - a))) hβ
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 1 + β)
  change r ^ 2 * weakTangentialEnergyDensity hu L y +
    ‖weakDifferential hu y (Lᗮ.starProjection (y - a))‖ ^ 2 ≤ _
  rw [hperp, map_sub]
  simp only [Pi.add_apply]
  nlinarith only [hweighted, hmul]

end DeGiorgi
