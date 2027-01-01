/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanCoordinates
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Orthogonal coordinate blocks and their actual tail isometries
-/

noncomputable section

namespace EuclideanSpace

variable {d : ℕ}

private theorem norm_sq_first_tail (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + ‖(finSuccEquivProd d x).2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem norm_insert_zero (y : EuclideanSpace ℝ (Fin d)) :
    ‖(finSuccEquivProd d).symm (0, y)‖ = ‖y‖ := by
  have hs := norm_sq_first_tail ((finSuccEquivProd d).symm (0, y))
  rw [ContinuousLinearEquiv.apply_symm_apply] at hs
  change ‖(finSuccEquivProd d).symm (0, y)‖ ^ 2 = 0 ^ 2 + ‖y‖ ^ 2 at hs
  nlinarith [norm_nonneg ((finSuccEquivProd d).symm (0, y)), norm_nonneg y]

private def firstTailMap
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
    (finSuccEquivProd d).toContinuousLinearMap).comp
    (A.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((finSuccEquivProd d).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))))

private theorem firstTailMap_reconstruct
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hA : ∀ x, A x 0 = x 0) (y : EuclideanSpace ℝ (Fin d)) :
    (finSuccEquivProd d).symm (0, firstTailMap A y) =
      A ((finSuccEquivProd d).symm (0, y)) := by
  apply (finSuccEquivProd d).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · change 0 = A ((finSuccEquivProd d).symm (0, y)) 0
    rw [hA]
    rfl
  · rfl

private theorem first_symm_eq
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hA : ∀ x, A x 0 = x 0) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    A.symm x 0 = x 0 := by
  have hx := hA (A.symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at hx
  exact hx.symm

/-- The actual orthogonal tail block of a map preserving coordinate 0. -/
def tailIsometryOfPreservesFirst
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hA : ∀ x, A x 0 = x 0) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearEquiv :=
    { toFun := firstTailMap A
      invFun := firstTailMap A.symm
      left_inv := fun y => by
        change (finSuccEquivProd d
          (A.symm ((finSuccEquivProd d).symm (0, firstTailMap A y)))).2 = y
        rw [firstTailMap_reconstruct A hA, LinearIsometryEquiv.symm_apply_apply,
          ContinuousLinearEquiv.apply_symm_apply]
      right_inv := fun y => by
        change (finSuccEquivProd d
          (A ((finSuccEquivProd d).symm (0, firstTailMap A.symm y)))).2 = y
        rw [firstTailMap_reconstruct A.symm (first_symm_eq A hA),
          LinearIsometryEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      map_add' := (firstTailMap A).map_add
      map_smul' := (firstTailMap A).map_smul }
  norm_map' y := by
    calc
      ‖firstTailMap A y‖ = ‖(finSuccEquivProd d).symm (0, firstTailMap A y)‖ :=
        (norm_insert_zero _).symm
      _ = ‖A ((finSuccEquivProd d).symm (0, y))‖ := by
        rw [firstTailMap_reconstruct A hA]
      _ = ‖y‖ := by rw [A.norm_map, norm_insert_zero]

private theorem map_first_axis
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hA : ∀ x, A x 0 = x 0) (t : ℝ) :
    A ((finSuccEquivProd d).symm (t, 0)) = (finSuccEquivProd d).symm (t, 0) := by
  let z := (finSuccEquivProd d).symm (t, (0 : EuclideanSpace ℝ (Fin d)))
  have hnorm : ‖z‖ ^ 2 = t ^ 2 := by
    have hs := norm_sq_first_tail z
    rw [ContinuousLinearEquiv.apply_symm_apply] at hs
    change ‖z‖ ^ 2 = t ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 at hs
    simpa only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] using hs
  have hs := norm_sq_first_tail (A z)
  rw [A.norm_map, hA, hnorm] at hs
  have htail : (finSuccEquivProd d (A z)).2 = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    change t ^ 2 = t ^ 2 + ‖(finSuccEquivProd d (A z)).2‖ ^ 2 at hs
    linarith
  apply (finSuccEquivProd d).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext (hA z) htail

/-- Full block form, including every nonzero face height. -/
theorem apply_insert_tailIsometryOfPreservesFirst
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hA : ∀ x, A x 0 = x 0) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    A ((finSuccEquivProd d).symm (t, y)) =
      (finSuccEquivProd d).symm (t, tailIsometryOfPreservesFirst A hA y) := by
  have hsplit : (finSuccEquivProd d).symm (t, y) =
      (finSuccEquivProd d).symm (t, 0) + (finSuccEquivProd d).symm (0, y) := by
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit, map_add, map_first_axis A hA,
    ← firstTailMap_reconstruct A hA, ← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  rfl

private theorem norm_ofLp_insert_zero (y : EuclideanSpace ℝ (Fin d)) :
    ‖((finSuccEquivProd d).symm (0, y)).ofLp‖ = ‖y.ofLp‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg y.ofLp)).mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ‖(0 : ℝ)‖ ≤ ‖y.ofLp‖
      simpa only [norm_zero] using norm_nonneg y.ofLp
    · exact norm_le_pi_norm y.ofLp j
  · apply (pi_norm_le_iff_of_nonneg
      (norm_nonneg ((finSuccEquivProd d).symm (0, y)).ofLp)).mpr
    intro j
    exact norm_le_pi_norm ((finSuccEquivProd d).symm (0, y)).ofLp j.succ

/-- Supremum-norm preservation descends to the actual tail block. This is
stronger than its Euclidean isometry property and is needed for cube faces. -/
theorem norm_ofLp_tailIsometryOfPreservesFirst
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hA : ∀ x, A x 0 = x 0)
    (hcube : ∀ x, ‖(A x).ofLp‖ = ‖x.ofLp‖) (y : EuclideanSpace ℝ (Fin d)) :
    ‖(tailIsometryOfPreservesFirst A hA y).ofLp‖ = ‖y.ofLp‖ := by
  calc
    ‖(tailIsometryOfPreservesFirst A hA y).ofLp‖ =
        ‖((finSuccEquivProd d).symm (0, firstTailMap A y)).ofLp‖ :=
      (norm_ofLp_insert_zero _).symm
    _ = ‖(A ((finSuccEquivProd d).symm (0, y))).ofLp‖ := by
      rw [firstTailMap_reconstruct A hA]
    _ = ‖y.ofLp‖ := by rw [hcube, norm_ofLp_insert_zero]

/-- Positive-height open cubes are carried onto themselves by the tail block. -/
theorem tailIsometryOfPreservesFirst_mem_openCube_iff
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hA : ∀ x, A x 0 = x 0)
    (hcube : ∀ x, ‖(A x).ofLp‖ = ‖x.ofLp‖) {h : ℝ} (hh : 0 < h)
    (y : EuclideanSpace ℝ (Fin d)) :
    (∀ i, |tailIsometryOfPreservesFirst A hA y i| < h) ↔ ∀ i, |y i| < h := by
  have ht := pi_norm_lt_iff hh (x := (tailIsometryOfPreservesFirst A hA y).ofLp)
  have hy := pi_norm_lt_iff hh (x := y.ofLp)
  rw [norm_ofLp_tailIsometryOfPreservesFirst A hA hcube] at ht
  simpa only [Real.norm_eq_abs] using ht.symm.trans hy

end EuclideanSpace
end
