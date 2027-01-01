/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.QuaternionCertificates
import RicciFlow.EtaSignature.UniversalEta

/-! # Exact Q8 regression through the certified rational evaluator -/

namespace RicciFlow.EtaSignature

open FiniteCyclicSubgroups IndexTheory SphericalCotangentDefect

/-- Kernel computation uses the four distinct carriers and the executable weights. -/
theorem rationalEta_quaternion_two : rationalEta quaternionCyclicWeights = 3 / 4 := by
  decide +kernel

/-- Independent comparison with the existing binary-dihedral closed formula. -/
theorem quaternion_two_comparison :
    (rationalEta quaternionCyclicWeights : ℝ) =
      cotangentDefect (quaternionRightAction.comp (binaryDihedralRep 2)) := by
  rw [rationalEta_quaternion_two, cotangentDefect_binaryDihedral]
  norm_num

open scoped Classical in
/-- The actual nonidentity matrix sum is -6, as derived from the new evaluator. -/
theorem quaternion_two_matrix_sum :
    (∑ g ∈ Finset.univ.erase (1 : QuaternionGroup 2),
      rotationCotProduct (standardMatrix
        ((quaternionRightAction.comp (binaryDihedralRep 2)) g).toLinearEquiv.toLinearMap)) =
      -6 := by
  have h := rationalEta_eq_cotangentDefect _ _ quaternionCyclicCertificates
  rw [rationalEta_quaternion_two] at h
  unfold cotangentDefect at h
  norm_num only [QuaternionGroup.card, Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] at h
  linarith

/-- The actual Q8 quotient spectral invariant, evaluated by the new certificates. -/
theorem etaEvenReal_evaluated_quaternion_two :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric
          (quaternionRightAction.comp (binaryDihedralRep 2))
          (det_quaternionRightAction_comp (binaryDihedralRep 2))
          (quaternionRightAction_comp_free _ (binaryDihedralRep_injective 2)))
        (orthogonalSphereQuotientManifold
          (quaternionRightAction.comp (binaryDihedralRep 2))
          (det_quaternionRightAction_comp (binaryDihedralRep 2))
          (quaternionRightAction_comp_free _ (binaryDihedralRep_injective 2))).orientation =
      3 / 4 := by
  rw [etaEvenReal_eq_rationalEta _ _ _ _ quaternionCyclicCertificates,
    rationalEta_quaternion_two]
  norm_num

/-- The actual Q8 quotient spectral invariant, evaluated by the new certificates. -/
theorem reducedEtaEvenReal_evaluated_quaternion_two :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric
          (quaternionRightAction.comp (binaryDihedralRep 2))
          (det_quaternionRightAction_comp (binaryDihedralRep 2))
          (quaternionRightAction_comp_free _ (binaryDihedralRep_injective 2)))
        (orthogonalSphereQuotientManifold
          (quaternionRightAction.comp (binaryDihedralRep 2))
          (det_quaternionRightAction_comp (binaryDihedralRep 2))
          (quaternionRightAction_comp_free _ (binaryDihedralRep_injective 2))).orientation =
      7 / 8 := by
  rw [reducedEtaEvenReal_eq_rationalEta _ _ _ _ quaternionCyclicCertificates,
    rationalEta_quaternion_two]
  norm_num

open scoped Classical in
/-- The actual defect contribution of the central C2 subgroup. -/
theorem quaternion_defect_central :
    subgroupDefectSum (quaternionRightAction.comp (binaryDihedralRep 2))
      (carrierSubgroup (powersCarrier (QuaternionGroup.a 2 : QuaternionGroup 2))
        (by decide +kernel)) = 0 := by
  have hs : (powersCarrier (QuaternionGroup.a 2 : QuaternionGroup 2)) ∈ cyclicCarriers _ := by
    decide +kernel
  have : NeZero (powersCarrier (QuaternionGroup.a 2 : QuaternionGroup 2)).card :=
    ⟨(card_pos _ hs).ne'⟩
  have h := (quaternionCyclicCertificates
    (powersCarrier (QuaternionGroup.a 2 : QuaternionGroup 2)) hs).defect_sum_eq
  have hval : ((quaternionCyclicWeights
    (powersCarrier (QuaternionGroup.a 2 : QuaternionGroup 2)) hs).val.val : ℤ) = 1 := by
    dsimp only [quaternionCyclicWeights]
    decide +kernel
  rw [hval, powersCarrier_quaternion_central_card] at h
  have harith : DedekindSum.dedekindSumRat 1 2 = 0 := by decide +kernel
  rw [harith] at h
  norm_num at h
  exact h

open scoped Classical in
/-- The actual primitive contribution of the central C2 subgroup. -/
theorem quaternion_primitive_central :
    orderSum (fun x : carrierSubgroup (powersCarrier (QuaternionGroup.a 2 : QuaternionGroup 2))
        (by decide +kernel) =>
      rotationCotProduct (standardMatrix
        ((quaternionRightAction.comp (binaryDihedralRep 2)) x).toLinearEquiv.toLinearMap)) 2 =
      0 := by
  have hs : (powersCarrier (QuaternionGroup.a 2 : QuaternionGroup 2)) ∈ cyclicCarriers _ := by
    decide +kernel
  have : NeZero (powersCarrier (QuaternionGroup.a 2 : QuaternionGroup 2)).card :=
    ⟨(card_pos _ hs).ne'⟩
  have h := (quaternionCyclicCertificates
    (powersCarrier (QuaternionGroup.a 2 : QuaternionGroup 2)) hs).primitive_defect_sum_eq
  have hval : ((quaternionCyclicWeights
    (powersCarrier (QuaternionGroup.a 2 : QuaternionGroup 2)) hs).val.val : ℤ) = 1 := by
    dsimp only [quaternionCyclicWeights]
    decide +kernel
  rw [hval, powersCarrier_quaternion_central_card] at h
  have harith : DedekindSum.primitiveSumRat 1 2 = 0 := by decide +kernel
  rw [harith] at h
  norm_num at h
  exact h

open scoped Classical in
/-- The actual defect contribution of the i C4 subgroup. -/
theorem quaternion_defect_i :
    subgroupDefectSum (quaternionRightAction.comp (binaryDihedralRep 2))
      (carrierSubgroup (powersCarrier (QuaternionGroup.a 3 : QuaternionGroup 2))
        (by decide +kernel)) = -2 := by
  have hs : (powersCarrier (QuaternionGroup.a 3 : QuaternionGroup 2)) ∈ cyclicCarriers _ := by
    decide +kernel
  have : NeZero (powersCarrier (QuaternionGroup.a 3 : QuaternionGroup 2)).card :=
    ⟨(card_pos _ hs).ne'⟩
  have h := (quaternionCyclicCertificates
    (powersCarrier (QuaternionGroup.a 3 : QuaternionGroup 2)) hs).defect_sum_eq
  have hval : ((quaternionCyclicWeights
    (powersCarrier (QuaternionGroup.a 3 : QuaternionGroup 2)) hs).val.val : ℤ) = 3 := by
    dsimp only [quaternionCyclicWeights]
    decide +kernel
  rw [hval, powersCarrier_quaternion_i_card] at h
  have harith : DedekindSum.dedekindSumRat 3 4 = -1 / 8 := by decide +kernel
  rw [harith] at h
  norm_num at h
  exact h

open scoped Classical in
/-- The actual primitive contribution of the i C4 subgroup. -/
theorem quaternion_primitive_i :
    orderSum (fun x : carrierSubgroup (powersCarrier (QuaternionGroup.a 3 : QuaternionGroup 2))
        (by decide +kernel) =>
      rotationCotProduct (standardMatrix
        ((quaternionRightAction.comp (binaryDihedralRep 2)) x).toLinearEquiv.toLinearMap)) 4 =
      -2 := by
  have hs : (powersCarrier (QuaternionGroup.a 3 : QuaternionGroup 2)) ∈ cyclicCarriers _ := by
    decide +kernel
  have : NeZero (powersCarrier (QuaternionGroup.a 3 : QuaternionGroup 2)).card :=
    ⟨(card_pos _ hs).ne'⟩
  have h := (quaternionCyclicCertificates
    (powersCarrier (QuaternionGroup.a 3 : QuaternionGroup 2)) hs).primitive_defect_sum_eq
  have hval : ((quaternionCyclicWeights
    (powersCarrier (QuaternionGroup.a 3 : QuaternionGroup 2)) hs).val.val : ℤ) = 3 := by
    dsimp only [quaternionCyclicWeights]
    decide +kernel
  rw [hval, powersCarrier_quaternion_i_card] at h
  have harith : DedekindSum.primitiveSumRat 3 4 = -1 / 2 := by decide +kernel
  rw [harith] at h
  norm_num at h
  exact h

open scoped Classical in
/-- The actual defect contribution of the j C4 subgroup. -/
theorem quaternion_defect_j :
    subgroupDefectSum (quaternionRightAction.comp (binaryDihedralRep 2))
      (carrierSubgroup (powersCarrier (QuaternionGroup.xa 2 : QuaternionGroup 2))
        (by decide +kernel)) = -2 := by
  have hs : (powersCarrier (QuaternionGroup.xa 2 : QuaternionGroup 2)) ∈ cyclicCarriers _ := by
    decide +kernel
  have : NeZero (powersCarrier (QuaternionGroup.xa 2 : QuaternionGroup 2)).card :=
    ⟨(card_pos _ hs).ne'⟩
  have h := (quaternionCyclicCertificates
    (powersCarrier (QuaternionGroup.xa 2 : QuaternionGroup 2)) hs).defect_sum_eq
  have hval : ((quaternionCyclicWeights
    (powersCarrier (QuaternionGroup.xa 2 : QuaternionGroup 2)) hs).val.val : ℤ) = 3 := by
    dsimp only [quaternionCyclicWeights]
    decide +kernel
  rw [hval, powersCarrier_quaternion_j_card] at h
  have harith : DedekindSum.dedekindSumRat 3 4 = -1 / 8 := by decide +kernel
  rw [harith] at h
  norm_num at h
  exact h

open scoped Classical in
/-- The actual primitive contribution of the j C4 subgroup. -/
theorem quaternion_primitive_j :
    orderSum (fun x : carrierSubgroup (powersCarrier (QuaternionGroup.xa 2 : QuaternionGroup 2))
        (by decide +kernel) =>
      rotationCotProduct (standardMatrix
        ((quaternionRightAction.comp (binaryDihedralRep 2)) x).toLinearEquiv.toLinearMap)) 4 =
      -2 := by
  have hs : (powersCarrier (QuaternionGroup.xa 2 : QuaternionGroup 2)) ∈ cyclicCarriers _ := by
    decide +kernel
  have : NeZero (powersCarrier (QuaternionGroup.xa 2 : QuaternionGroup 2)).card :=
    ⟨(card_pos _ hs).ne'⟩
  have h := (quaternionCyclicCertificates
    (powersCarrier (QuaternionGroup.xa 2 : QuaternionGroup 2)) hs).primitive_defect_sum_eq
  have hval : ((quaternionCyclicWeights
    (powersCarrier (QuaternionGroup.xa 2 : QuaternionGroup 2)) hs).val.val : ℤ) = 3 := by
    dsimp only [quaternionCyclicWeights]
    decide +kernel
  rw [hval, powersCarrier_quaternion_j_card] at h
  have harith : DedekindSum.primitiveSumRat 3 4 = -1 / 2 := by decide +kernel
  rw [harith] at h
  norm_num at h
  exact h

open scoped Classical in
/-- The actual defect contribution of the k C4 subgroup. -/
theorem quaternion_defect_k :
    subgroupDefectSum (quaternionRightAction.comp (binaryDihedralRep 2))
      (carrierSubgroup (powersCarrier (QuaternionGroup.xa 1 : QuaternionGroup 2))
        (by decide +kernel)) = -2 := by
  have hs : (powersCarrier (QuaternionGroup.xa 1 : QuaternionGroup 2)) ∈ cyclicCarriers _ := by
    decide +kernel
  have : NeZero (powersCarrier (QuaternionGroup.xa 1 : QuaternionGroup 2)).card :=
    ⟨(card_pos _ hs).ne'⟩
  have h := (quaternionCyclicCertificates
    (powersCarrier (QuaternionGroup.xa 1 : QuaternionGroup 2)) hs).defect_sum_eq
  have hval : ((quaternionCyclicWeights
    (powersCarrier (QuaternionGroup.xa 1 : QuaternionGroup 2)) hs).val.val : ℤ) = 3 := by
    dsimp only [quaternionCyclicWeights]
    decide +kernel
  rw [hval, powersCarrier_quaternion_k_card] at h
  have harith : DedekindSum.dedekindSumRat 3 4 = -1 / 8 := by decide +kernel
  rw [harith] at h
  norm_num at h
  exact h

open scoped Classical in
/-- The actual primitive contribution of the k C4 subgroup. -/
theorem quaternion_primitive_k :
    orderSum (fun x : carrierSubgroup (powersCarrier (QuaternionGroup.xa 1 : QuaternionGroup 2))
        (by decide +kernel) =>
      rotationCotProduct (standardMatrix
        ((quaternionRightAction.comp (binaryDihedralRep 2)) x).toLinearEquiv.toLinearMap)) 4 =
      -2 := by
  have hs : (powersCarrier (QuaternionGroup.xa 1 : QuaternionGroup 2)) ∈ cyclicCarriers _ := by
    decide +kernel
  have : NeZero (powersCarrier (QuaternionGroup.xa 1 : QuaternionGroup 2)).card :=
    ⟨(card_pos _ hs).ne'⟩
  have h := (quaternionCyclicCertificates
    (powersCarrier (QuaternionGroup.xa 1 : QuaternionGroup 2)) hs).primitive_defect_sum_eq
  have hval : ((quaternionCyclicWeights
    (powersCarrier (QuaternionGroup.xa 1 : QuaternionGroup 2)) hs).val.val : ℤ) = 3 := by
    dsimp only [quaternionCyclicWeights]
    decide +kernel
  rw [hval, powersCarrier_quaternion_k_card] at h
  have harith : DedekindSum.primitiveSumRat 3 4 = -1 / 2 := by decide +kernel
  rw [harith] at h
  norm_num at h
  exact h

end RicciFlow.EtaSignature
