/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import RicciFlow.Analysis.LinearAlgebra.EuclideanMatrixPerturbation

/-! Euclidean volume and ball inclusion for actual matrix image ellipsoids. -/

noncomputable section
open Set MeasureTheory WithLp
open scoped Matrix.Norms.Operator ENNReal
namespace Matrix

/-- The actual Euclidean coordinate action changes volume by its absolute
matrix determinant. The statement includes arbitrary sets and rank zero. -/
theorem volume_image_toEuclideanLin {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin k))) :
    volume (A.toEuclideanLin '' S) = ENNReal.ofReal |A.det| * volume S := by
  rw [MeasureTheory.Measure.addHaar_image_linearMap]
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

/-- A positive determinant lower bound gives the matching Euclidean image
volume lower bound, with no shape or measurability surrogate. -/
theorem volume_image_toEuclideanLin_lower {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {c : ℝ} (hc : c ≤ A.det) (S : Set (EuclideanSpace ℝ (Fin k))) :
    ENNReal.ofReal c * volume S ≤ volume (A.toEuclideanLin '' S) := by
  rw [volume_image_toEuclideanLin]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hc.trans (le_abs_self _))) le_rfl

/-- An explicit inverse norm bound puts a Euclidean ball inside the image
ellipsoid. The rank factor converts the infinity operator norm to Euclidean norm. -/
theorem ball_subset_image_ball_toEuclideanLin_of_inverse_norm {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.det ≠ 0) {B r : ℝ}
    (hB : 0 < B) (hbound : ‖A⁻¹‖ ≤ B) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (r / (((k : ℝ) + 1) * B)) ⊆
      A.toEuclideanLin '' Metric.ball 0 r := by
  intro x hx
  refine ⟨A⁻¹.toEuclideanLin x, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have hnorm : ‖A⁻¹.toEuclideanLin x‖ ≤ (k : ℝ) * ‖A⁻¹‖ * ‖x‖ := by
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, toLp_ofLp] using
        Matrix.norm_toLp_mulVec_le A⁻¹ (ofLp x)
    have hnonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hfactor : 0 < ((k : ℝ) + 1) * B := by positivity
    calc
      _ ≤ (k : ℝ) * ‖A⁻¹‖ * ‖x‖ := hnorm
      _ ≤ (((k : ℝ) + 1) * B) * ‖x‖ := by gcongr; linarith
      _ < r := by
        have hh := (lt_div_iff₀ hfactor).mp hx
        nlinarith only [hh]
  · change (Matrix.toLpLin 2 2 A) ((Matrix.toLpLin 2 2 A⁻¹) x) = x
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), Matrix.toLpLin_one,
      LinearMap.id_apply]

end Matrix
