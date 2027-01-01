/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.L2Product
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Transverse growth from Euclidean product balls

All ambient balls use the canonical `WithLp 2` product metric. Their preimages
under `toLp` are measured using the actual product measure on the factors.
Rectangular inclusions and the exact Lebesgue interval measure transfer an
ambient relative-growth bound to the transverse factor. No division by a
transverse mass, noncollapse assumption, or finiteness hypothesis is needed.
The scale corollary matches the anisotropic-cover input. Obtaining the ambient
comparison on an actual Ricci limit remains a separate geometric theorem.
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace WithLp

/-- A radius-`R` coordinate box fits inside the Euclidean radius-`2R` ball. -/
theorem Icc_prod_closedBall_subset_preimage_closedBall
    {Y : Type*} [PseudoMetricSpace Y] (y : Y) {R : ℝ} (hR : 0 ≤ R) :
    Icc (-R) R ×ˢ closedBall y R ⊆
      (toLp 2 : ℝ × Y → WithLp 2 (ℝ × Y)) ⁻¹' closedBall (toLp 2 (0, y)) (2 * R) := by
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  have habs : |a| ≤ R := abs_le.mpr ha
  have hd : dist b y ≤ R := hb
  have heq := prod_dist_sq_eq_of_L2 (toLp 2 (a, b)) (toLp 2 (0, y))
  change dist (toLp 2 (a, b)) (toLp 2 (0, y)) ^ 2 = dist a 0 ^ 2 + dist b y ^ 2 at heq
  rw [Real.dist_eq, sub_zero] at heq
  change dist (toLp 2 (a, b)) (toLp 2 (0, y)) ≤ 2 * R
  have ha2 := (sq_le_sq₀ (abs_nonneg a) hR).mpr habs
  have hb2 := (sq_le_sq₀ dist_nonneg hR).mpr hd
  nlinarith [dist_nonneg (x := toLp 2 (a,b)) (y := toLp 2 (0,y))]

/-- Each coordinate distance is bounded by the Euclidean product distance. -/
theorem preimage_closedBall_subset_Icc_prod_closedBall
    {Y : Type*} [PseudoMetricSpace Y] (y : Y) (t : ℝ) :
    (toLp 2 : ℝ × Y → WithLp 2 (ℝ × Y)) ⁻¹' closedBall (toLp 2 (0, y)) t ⊆
      Icc (-t) t ×ˢ closedBall y t := by
  rintro ⟨a, b⟩ h
  change dist (toLp 2 (a, b)) (toLp 2 (0, y)) ≤ t at h
  have ha := (dist_fst_le (toLp 2 (a, b)) (toLp 2 (0, y))).trans h
  have hb := (dist_snd_le (toLp 2 (a, b)) (toLp 2 (0, y))).trans h
  change dist a 0 ≤ t at ha
  rw [Real.dist_eq, sub_zero] at ha
  exact ⟨abs_le.mp ha, hb⟩
end WithLp

namespace MeasureTheory

/-- Ambient product-ball growth yields transverse growth with the longitudinal
volume ratio removed. The transverse measures may be zero or infinite. -/
theorem closedBall_measure_growth_of_L2_product
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] (y : Y) {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t)
    {C : ℝ≥0∞}
    (hgrowth : (volume.prod ν)
      ((WithLp.toLp 2 : ℝ × Y → WithLp 2 (ℝ × Y)) ⁻¹'
        closedBall (WithLp.toLp 2 (0, y)) (2 * R)) ≤
      C * (volume.prod ν)
      ((WithLp.toLp 2 : ℝ × Y → WithLp 2 (ℝ × Y)) ⁻¹'
        closedBall (WithLp.toLp 2 (0, y)) t)) :
    ν (closedBall y R) ≤ C * ENNReal.ofReal (t / R) * ν (closedBall y t) := by
  have h := (measure_mono (WithLp.Icc_prod_closedBall_subset_preimage_closedBall y hR.le)).trans
    (hgrowth.trans (mul_le_mul' le_rfl
      (measure_mono (WithLp.preimage_closedBall_subset_Icc_prod_closedBall y t))))
  rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc] at h
  have hscalar : ENNReal.ofReal (t - -t) =
      ENNReal.ofReal (t / R) * ENNReal.ofReal (R - -R) := by
    rw [← ENNReal.ofReal_mul (div_nonneg ht hR.le)]
    congr 1
    field_simp
  rw [hscalar] at h
  have h0 : ENNReal.ofReal (R - -R) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hfin : ENNReal.ofReal (R - -R) ≠ ⊤ := ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_iff_left h0 hfin).mp
  calc
    _ = ENNReal.ofReal (R - -R) * ν (closedBall y R) := mul_comm _ _
    _ ≤ C * (ENNReal.ofReal (t / R) * ENNReal.ofReal (R - -R) * ν (closedBall y t)) := h
    _ = _ := by ac_rfl

/-- The ambient radii `7r` and `r/6` yield the transverse radii required by the
anisotropic covering theorem, with coefficient `C / 21`. -/
theorem closedBall_measure_growth_of_L2_product_scale
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] (y : Y) {r : ℝ} (hr : 0 < r)
    {C : ℝ≥0}
    (hgrowth : (volume.prod ν)
      ((WithLp.toLp 2 : ℝ × Y → WithLp 2 (ℝ × Y)) ⁻¹'
        closedBall (WithLp.toLp 2 (0, y)) (7 * r)) ≤
      (C : ℝ≥0∞) * (volume.prod ν)
      ((WithLp.toLp 2 : ℝ × Y → WithLp 2 (ℝ × Y)) ⁻¹'
        closedBall (WithLp.toLp 2 (0, y)) (r / 6))) :
    ν (closedBall y (7 * r / 2)) ≤
      ((C / 21 : ℝ≥0) : ℝ≥0∞) * ν (closedBall y (r / 6)) := by
  have hh := closedBall_measure_growth_of_L2_product ν y
    (by positivity : 0 < 7 * r / 2) (by positivity : 0 ≤ r / 6)
    (C := (C : ℝ≥0∞)) (by simpa only [show 2 * (7 * r / 2) = 7 * r by ring] using hgrowth)
  have heq : r / 6 / (7 * r / 2) = (1 : ℝ) / 21 := by field_simp; ring
  rw [heq] at hh
  norm_num [ENNReal.ofReal_div_of_pos, ENNReal.coe_div, div_eq_mul_inv] at hh ⊢
  exact hh

end MeasureTheory
