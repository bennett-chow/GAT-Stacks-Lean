/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.InnerProductSpace.HilbertSchmidt
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
/-!
# Hilbert--Schmidt control of directions and projections

The Hilbert--Schmidt square dominates the squared operator action. Restricting to
a subspace gives the corresponding tangential bound, and the orthogonal splitting
compares perpendicular and full directional energies. These estimates support
basis-independent quantitative symmetry for weak maps.

The Hilbert--Schmidt inner product and its basis invariance are reused from the
pinned DifferentialGeometry library.
-/

open scoped RealInnerProductSpace
noncomputable section
namespace ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- The Hilbert--Schmidt square is nonnegative. -/
theorem hilbertSchmidtInner_self_nonneg (A : E →L[ℝ] F) : 0 ≤ A.hilbertSchmidtInner A := by
  rw [hilbertSchmidtInner]
  exact Finset.sum_nonneg fun i _ => real_inner_self_nonneg
/-- Hilbert--Schmidt control of the image of a vector. -/
theorem norm_apply_sq_le_hilbertSchmidtInner_mul (A : E →L[ℝ] F) (x : E) :
    ‖A x‖ ^ 2 ≤ A.hilbertSchmidtInner A * ‖x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  have htri : ‖A x‖ ≤ ∑ i, |⟪b i, x⟫| * ‖A (b i)‖ := by
    calc
      ‖A x‖ = ‖∑ i, ⟪b i, x⟫ • A (b i)‖ := by
        simp_rw [← map_smul]
        rw [← map_sum, b.sum_repr']
      _ ≤ _ := by
        have hh := norm_sum_le (s := Finset.univ) (f := fun i => ⟪b i, x⟫ • A (b i))
        simpa only [norm_smul, Real.norm_eq_abs] using hh
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |⟪b i, x⟫|) (fun i => ‖A (b i)‖)
  simp only [sq_abs, b.sum_sq_inner_right] at hcs
  rw [hilbertSchmidtInner_eq_sum b]
  simpa only [real_inner_self_eq_norm_sq, mul_comm] using
    (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
end ContinuousLinearMap
namespace ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- The tangential Hilbert--Schmidt square controls the projected direction. -/
theorem norm_apply_starProjection_sq_le (A : E →L[ℝ] F) (L : Submodule ℝ E) (z : E) :
    ‖A (L.starProjection z)‖ ^ 2 ≤
      (A.comp L.subtypeL).hilbertSchmidtInner (A.comp L.subtypeL) * ‖z‖ ^ 2 := by
  have hh := (A.comp L.subtypeL).norm_apply_sq_le_hilbertSchmidtInner_mul
    (L.orthogonalProjectionOnto z)
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (hilbertSchmidtInner_self_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) (L.norm_orthogonalProjectionOnto_apply_le z) 2

private theorem norm_sub_sq_le_two_mul (v w : F) :
    ‖v - w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  nlinarith only [norm_sub_sq_real v w, norm_add_sq_real v w, sq_nonneg ‖v + w‖]

/-- Compare the perpendicular radial image with full and tangential images. -/
theorem norm_apply_starProjection_orthogonal_sq_le (A : E →L[ℝ] F)
    (L : Submodule ℝ E) (z : E) :
    ‖A (Lᗮ.starProjection z)‖ ^ 2 ≤ 2 * ‖A z‖ ^ 2 +
      2 * ((A.comp L.subtypeL).hilbertSchmidtInner (A.comp L.subtypeL) * ‖z‖ ^ 2) := by
  rw [Submodule.starProjection_orthogonal_val, map_sub]
  exact (norm_sub_sq_le_two_mul _ _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (A.norm_apply_starProjection_sq_le L z)
      (by norm_num : (0 : ℝ) ≤ 2)))

/-- The full image is controlled by perpendicular and tangential energies. -/
theorem norm_apply_sq_le_two_mul_projection_energy (A : E →L[ℝ] F)
    (L : Submodule ℝ E) (z : E) :
    ‖A z‖ ^ 2 ≤ 2 * ((A.comp L.subtypeL).hilbertSchmidtInner (A.comp L.subtypeL) * ‖z‖ ^ 2 +
      ‖A (Lᗮ.starProjection z)‖ ^ 2) := by
  have hh := norm_sub_sq_le_two_mul (A (Lᗮ.starProjection z)) (- A (L.starProjection z))
  rw [sub_neg_eq_add, norm_neg, ← map_add, add_comm,
    L.starProjection_add_starProjection_orthogonal] at hh
  have hp := A.norm_apply_starProjection_sq_le L z
  linarith
end ContinuousLinearMap
