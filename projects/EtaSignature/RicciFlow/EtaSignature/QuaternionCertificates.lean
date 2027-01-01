/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.GeneratorCertificate
import RicciFlow.EtaSignature.CyclicEvaluation
import RicciFlow.GroupTheory.CyclicSubgroups.Examples

/-!
# Oriented certificates for the actual quaternion group action

The central generator is `a 2`; the three order-four generators are `a 3`,
`xa 2`, and `xa 1`, represented by the unit quaternions `-i`, `-j`, and `-k`.
The respective positive frames have columns `(1,i,j,k)`, `(1,j,k,i)`,
and `(1,k,i,j)`. Every residue weight is `-1`.
-/

namespace RicciFlow.EtaSignature

open FiniteCyclicSubgroups IndexTheory.SphericalCotangentDefect
open scoped Matrix

private def frameJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0]

private def frameK : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0]

private theorem frameJ_orthogonal : frameJᵀ * frameJ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [frameJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem frameK_orthogonal : frameKᵀ * frameK = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [frameK, Matrix.mul_apply, Fin.sum_univ_four]

private theorem frameJ_positive : frameJ.det = 1 := by
  norm_num [frameJ, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_three]

private theorem frameK_positive : frameK.det = 1 := by
  norm_num [frameK, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_three]

private theorem circle_four_one : (ZMod.toCircle (1 : ZMod 4) : ℂ) = Complex.I := by
  rw [show (1 : ZMod 4) = (1 : ℕ) by rfl, ZMod.toCircle_natCast]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) / (4 : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  norm_num only [Nat.cast_one, Nat.cast_ofNat]
  rw [h, Complex.exp_ofReal_mul_I]
  simp

private theorem circle_four_two : (ZMod.toCircle (2 : ZMod 4) : ℂ) = -1 := by
  rw [show (2 : ZMod 4) = 1 + 1 by decide +kernel, AddChar.map_add_eq_mul, Circle.coe_mul,
    circle_four_one, Complex.I_mul_I]

private theorem circle_four_three : (ZMod.toCircle (3 : ZMod 4) : ℂ) = -Complex.I := by
  rw [show (3 : ZMod 4) = 2 + 1 by decide +kernel, AddChar.map_add_eq_mul, Circle.coe_mul,
    circle_four_two, circle_four_one]
  ring

private theorem quaternion_central :
    (binaryDihedralRep 2 (.a 2) : Quaternion ℝ) = ⟨-1, 0, 0, 0⟩ := by
  change Quaternion.coeComplex (ZMod.toCircle (2 : ZMod 4) : ℂ) = _
  rw [circle_four_two]
  ext <;> simp

private theorem quaternion_i :
    (binaryDihedralRep 2 (.a 3) : Quaternion ℝ) = ⟨0, -1, 0, 0⟩ := by
  change Quaternion.coeComplex (ZMod.toCircle (3 : ZMod 4) : ℂ) = _
  rw [circle_four_three]
  ext <;> simp

private theorem quaternion_j :
    (binaryDihedralRep 2 (.xa 2) : Quaternion ℝ) = ⟨0, 0, -1, 0⟩ := by
  change quatJ * Quaternion.coeComplex (ZMod.toCircle (2 : ZMod 4) : ℂ) = _
  rw [circle_four_two]
  ext <;> simp [quatJ]

private theorem quaternion_k :
    (binaryDihedralRep 2 (.xa 1) : Quaternion ℝ) = ⟨0, 0, 0, -1⟩ := by
  change quatJ * Quaternion.coeComplex (ZMod.toCircle (1 : ZMod 4) : ℂ) = _
  rw [circle_four_one]
  ext <;> simp [quatJ]

private theorem lens_four_neg_one_matrix :
    standardMatrix (lensAction 4 (-1) (Multiplicative.ofAdd 1)).toLinearEquiv.toLinearMap =
      !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] := by
  change standardMatrix (torusIsometry (ZMod.toCircle (1 : ZMod 4))
    (ZMod.toCircle ((-1 : ZMod 4) * 1))).toLinearEquiv.toLinearMap = _
  rw [standardMatrix_torusIsometry]
  have hw : (-1 : ZMod 4) * 1 = 3 := by decide +kernel
  rw [hw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torusMatrix, circle_four_one, circle_four_three]

private theorem quaternion_matrix_central :
    standardMatrix ((quaternionRightAction.comp (binaryDihedralRep 2))
      (.a 2)).toLinearEquiv.toLinearMap =
      1 * standardMatrix (lensAction 2 (-1)
        (Multiplicative.ofAdd 1)).toLinearEquiv.toLinearMap * (1 : Matrix _ _ ℝ)ᵀ := by
  simp only [MonoidHom.comp_apply, standardMatrix_quaternionRightAction, quaternion_central,
    standardMatrix_lensAction]
  have hangle : lensAngle (1 : ZMod 2) = Real.pi := by
    norm_num [lensAngle, ZMod.val_one]
  have hweight : (-1 : ZMod 2) * 1 = 1 := by decide +kernel
  change rightConjMulMatrix ⟨-1, 0, 0, 0⟩ =
    1 * blockRotation (lensAngle (1 : ZMod 2)) (lensAngle ((-1 : ZMod 2) * 1)) * 1ᵀ
  rw [hweight, hangle]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rightConjMulMatrix, blockRotation, Matrix.mul_apply,
      Fin.sum_univ_four]

private theorem quaternion_matrix_i :
    standardMatrix ((quaternionRightAction.comp (binaryDihedralRep 2))
      (.a 3)).toLinearEquiv.toLinearMap =
      1 * standardMatrix (lensAction 4 (-1)
        (Multiplicative.ofAdd 1)).toLinearEquiv.toLinearMap * (1 : Matrix _ _ ℝ)ᵀ := by
  simp only [MonoidHom.comp_apply, standardMatrix_quaternionRightAction, quaternion_i,
    lens_four_neg_one_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rightConjMulMatrix, Matrix.mul_apply,
      Fin.sum_univ_four]

private theorem quaternion_matrix_j :
    standardMatrix ((quaternionRightAction.comp (binaryDihedralRep 2))
      (.xa 2)).toLinearEquiv.toLinearMap =
      frameJ * standardMatrix (lensAction 4 (-1)
        (Multiplicative.ofAdd 1)).toLinearEquiv.toLinearMap * (frameJ : Matrix _ _ ℝ)ᵀ := by
  simp only [MonoidHom.comp_apply, standardMatrix_quaternionRightAction, quaternion_j,
    lens_four_neg_one_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rightConjMulMatrix, frameJ, Matrix.mul_apply,
      Fin.sum_univ_four]

private theorem quaternion_matrix_k :
    standardMatrix ((quaternionRightAction.comp (binaryDihedralRep 2))
      (.xa 1)).toLinearEquiv.toLinearMap =
      frameK * standardMatrix (lensAction 4 (-1)
        (Multiplicative.ofAdd 1)).toLinearEquiv.toLinearMap * (frameK : Matrix _ _ ℝ)ᵀ := by
  simp only [MonoidHom.comp_apply, standardMatrix_quaternionRightAction, quaternion_k,
    lens_four_neg_one_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rightConjMulMatrix, frameK, Matrix.mul_apply,
      Fin.sum_univ_four]

private noncomputable def castNegOneCertificate
    {G : Type*} [Group G]
    {ρ : G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))}
    {H : Subgroup G} {d e : ℕ} [NeZero d] [NeZero e] (h : d = e)
    (c : CyclicRestrictionCertificate ρ H e (-1)) :
    CyclicRestrictionCertificate ρ H d (-1) := by
  subst e
  exact c

/-- Executable weights for all four distinct cyclic subgroups of Q8. -/
def quaternionCyclicWeights : CyclicWeights (QuaternionGroup 2) := fun _ _ => -1

/-- Oriented generator certificates for the existing right quaternion action of Q8. -/
noncomputable def quaternionCyclicCertificates :
    CyclicCertificates (quaternionRightAction.comp (binaryDihedralRep 2))
      quaternionCyclicWeights := by
  classical
  intro s hs
  have : NeZero s.card := ⟨(card_pos s hs).ne'⟩
  have hs' := hs
  rw [cyclicCarriers_quaternion_two] at hs'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
  by_cases h0 : s = powersCarrier (QuaternionGroup.a 2 : QuaternionGroup 2)
  · subst s
    have hg : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1 := by decide +kernel
    let H := carrierSubgroup (powersCarrier (QuaternionGroup.a 2 : QuaternionGroup 2)) hs
    have hd : Nat.card H = 2 := by
      rw [card_carrierSubgroup, powersCarrier_quaternion_central_card]
    have cert := CyclicRestrictionCertificate.ofGenerator
      (quaternionRightAction.comp (binaryDihedralRep 2)) H (d := 2) (-1)
      ⟨(QuaternionGroup.a 2 : QuaternionGroup 2),
          (mem_powersCarrier (QuaternionGroup.a 2 : QuaternionGroup 2)
            (QuaternionGroup.a 2 : QuaternionGroup 2)).mpr
            (Subgroup.mem_zpowers (QuaternionGroup.a 2 : QuaternionGroup 2))⟩
      (generates_carrierSubgroup _ hg) hd 1
      (by simp) (by simp) quaternion_matrix_central
    exact castNegOneCertificate powersCarrier_quaternion_central_card cert
  · by_cases h1 : s = powersCarrier (QuaternionGroup.a 3 : QuaternionGroup 2)
    · subst s
      have hg : (QuaternionGroup.a 3 : QuaternionGroup 2) ≠ 1 := by decide +kernel
      let H := carrierSubgroup (powersCarrier (QuaternionGroup.a 3 : QuaternionGroup 2)) hs
      have hd : Nat.card H = 4 := by
        rw [card_carrierSubgroup, powersCarrier_quaternion_i_card]
      have cert := CyclicRestrictionCertificate.ofGenerator
        (quaternionRightAction.comp (binaryDihedralRep 2)) H (d := 4) (-1)
        ⟨(QuaternionGroup.a 3 : QuaternionGroup 2),
          (mem_powersCarrier (QuaternionGroup.a 3 : QuaternionGroup 2)
            (QuaternionGroup.a 3 : QuaternionGroup 2)).mpr
            (Subgroup.mem_zpowers (QuaternionGroup.a 3 : QuaternionGroup 2))⟩
        (generates_carrierSubgroup _ hg) hd 1
        (by simp) (by simp) quaternion_matrix_i
      exact castNegOneCertificate powersCarrier_quaternion_i_card cert
    · by_cases h2 : s = powersCarrier (QuaternionGroup.xa 2 : QuaternionGroup 2)
      · subst s
        have hg : (QuaternionGroup.xa 2 : QuaternionGroup 2) ≠ 1 := by decide +kernel
        let H := carrierSubgroup (powersCarrier (QuaternionGroup.xa 2 : QuaternionGroup 2)) hs
        have hd : Nat.card H = 4 := by
          rw [card_carrierSubgroup, powersCarrier_quaternion_j_card]
        have cert := CyclicRestrictionCertificate.ofGenerator
          (quaternionRightAction.comp (binaryDihedralRep 2)) H (d := 4) (-1)
          ⟨(QuaternionGroup.xa 2 : QuaternionGroup 2),
          (mem_powersCarrier (QuaternionGroup.xa 2 : QuaternionGroup 2)
            (QuaternionGroup.xa 2 : QuaternionGroup 2)).mpr
            (Subgroup.mem_zpowers (QuaternionGroup.xa 2 : QuaternionGroup 2))⟩
          (generates_carrierSubgroup _ hg) hd frameJ
          frameJ_orthogonal frameJ_positive quaternion_matrix_j
        exact castNegOneCertificate powersCarrier_quaternion_j_card cert
      · have h3 : s = powersCarrier (QuaternionGroup.xa 1 : QuaternionGroup 2) :=
          hs'.resolve_left h0 |>.resolve_left h1 |>.resolve_left h2
        subst s
        have hg : (QuaternionGroup.xa 1 : QuaternionGroup 2) ≠ 1 := by decide +kernel
        let H := carrierSubgroup (powersCarrier (QuaternionGroup.xa 1 : QuaternionGroup 2)) hs
        have hd : Nat.card H = 4 := by
          rw [card_carrierSubgroup, powersCarrier_quaternion_k_card]
        have cert := CyclicRestrictionCertificate.ofGenerator
          (quaternionRightAction.comp (binaryDihedralRep 2)) H (d := 4) (-1)
          ⟨(QuaternionGroup.xa 1 : QuaternionGroup 2),
          (mem_powersCarrier (QuaternionGroup.xa 1 : QuaternionGroup 2)
            (QuaternionGroup.xa 1 : QuaternionGroup 2)).mpr
            (Subgroup.mem_zpowers (QuaternionGroup.xa 1 : QuaternionGroup 2))⟩
          (generates_carrierSubgroup _ hg) hd frameK
          frameK_orthogonal frameK_positive quaternion_matrix_k
        exact castNegOneCertificate powersCarrier_quaternion_k_card cert

end RicciFlow.EtaSignature
