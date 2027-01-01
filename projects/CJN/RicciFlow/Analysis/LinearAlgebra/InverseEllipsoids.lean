/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.LinearAlgebra.EuclideanMatrixVolume

/-! Translated inverse ellipsoids, their exact membership test and actual Euclidean volume. -/

noncomputable section
open Set MeasureTheory WithLp
open scoped Matrix.Norms.Operator ENNReal
namespace Matrix

/-- The translated inverse ellipsoid used in the CJN covering argument. -/
def inverseEllipsoid {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  (fun v => z + A⁻¹.toEuclideanLin v) '' Metric.ball 0 r

/-- Membership is exactly the transformed coordinate-displacement test;
the coordinate translation is retained. -/
theorem mem_inverseEllipsoid_iff {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.det ≠ 0) (z w : EuclideanSpace ℝ (Fin k)) (r : ℝ) :
    w ∈ inverseEllipsoid A z r ↔ ‖A.toEuclideanLin (w - z)‖ < r := by
  have hright (v : EuclideanSpace ℝ (Fin k)) :
      A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
    change (toLpLin 2 2 A) ((toLpLin 2 2 A⁻¹) v) = v
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), toLpLin_one, LinearMap.id_apply]
  have hleft (v : EuclideanSpace ℝ (Fin k)) :
      A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
    change (toLpLin 2 2 A⁻¹) ((toLpLin 2 2 A) v) = v
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), toLpLin_one, LinearMap.id_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa only [add_sub_cancel_left, hright, Metric.mem_ball, dist_zero_right] using hv
  · intro hw
    refine ⟨A.toEuclideanLin (w - z), ?_, ?_⟩
    · simpa only [Metric.mem_ball, dist_zero_right] using hw
    · dsimp only
      rw [hleft]
      abel_nf

/-- Actual Lebesgue volume of the translated inverse ellipsoid, with no
measurability or shape proxy. -/
theorem volume_inverseEllipsoid {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (r : ℝ) :
    volume (inverseEllipsoid A z r) =
      ENNReal.ofReal |A⁻¹.det| * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) r) := by
  have htranslate (S : Set (EuclideanSpace ℝ (Fin k))) :
      volume ((fun v => z + v) '' S) = volume S := by
    have he : (fun v => z + v) '' S = (fun v => -z + v) ⁻¹' S := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        simpa only [mem_preimage, neg_add_cancel_left] using hv
      · intro hw
        refine ⟨-z + w, hw, ?_⟩
        abel_nf
    rw [he, measure_preimage_add]
  unfold inverseEllipsoid
  rw [← Set.image_image (fun v => z + v) A⁻¹.toEuclideanLin,
    htranslate, volume_image_toEuclideanLin]

/-- A positive determinant lower bound gives an upper bound for the actual
inverse-image volume. This is the direction required by a covering sum. -/
theorem volume_inverseEllipsoid_le_of_det_lower {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) {c : ℝ} (hc : 0 < c) (hdet : c ≤ A.det)
    (z : EuclideanSpace ℝ (Fin k)) (r : ℝ) :
    volume (inverseEllipsoid A z r) ≤
      ENNReal.ofReal c⁻¹ * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) r) := by
  rw [volume_inverseEllipsoid, det_nonsing_inv, Ring.inverse_eq_inv]
  have hA : 0 < A.det := hc.trans_le hdet
  rw [abs_of_pos (inv_pos.mpr hA)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (inv_anti₀ hc hdet)) le_rfl

end Matrix
