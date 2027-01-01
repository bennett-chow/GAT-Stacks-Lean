/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedralRealization
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedralCyclic
import RicciFlow.EtaSignature.RightQuaternionEta

/-! # Exact eta of the actual binary octahedral spherical space form -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect
open scoped Quaternion

set_option maxRecDepth 8192 in
/-- Kernel evaluation on the 48-element group and its 21 distinct cyclic carriers. -/
theorem rightQuaternionEta_binaryOctahedral :
    rightQuaternionEta BinaryOctahedral.Group = 121 / 72 := by
  unfold rightQuaternionEta rationalEta rightQuaternionWeights
  rw [BinaryOctahedral.card, BinaryOctahedral.cyclic_carriers_eq]
  decide +kernel

/-- The actual right action has intrinsic matrix defect 121/72. -/
theorem cotangentDefect_binaryOctahedral :
    cotangentDefect (quaternionRightAction.comp BinaryOctahedral.representation) =
      121 / 72 := by
  rw [← rightQuaternionEta_eq_cotangentDefect _ BinaryOctahedral.representation_injective,
    rightQuaternionEta_binaryOctahedral]
  norm_num

open scoped Classical in
/-- Independent direct-coordinate check of the actual matrix defect. -/
theorem cotangentDefect_binaryOctahedral_direct :
    cotangentDefect (quaternionRightAction.comp BinaryOctahedral.representation) =
      121 / 72 := by
  rw [cotangentDefect_quaternionRightAction _ BinaryOctahedral.representation_injective,
    Finset.sum_erase _ (by simp), BinaryOctahedral.card]
  let : Fact (¬ IsSquare (2 : ℚ)) := ⟨by
    rw [← irrational_sqrt_ratCast_iff_of_nonneg (by norm_num)]
    simpa only [Rat.cast_ofNat, Nat.cast_ofNat] using
      (Nat.Prime.irrational_sqrt (show Nat.Prime 2 by decide))⟩
  have hsum : (∑ g : BinaryOctahedral.Group,
      (1 + (BinaryOctahedral.representation g : ℍ).re) /
        (1 - (BinaryOctahedral.representation g : ℍ).re)) = (242 / 3 : ℝ) := by
    change (∑ g : BinaryOctahedral.Group,
      (1 + (QuadraticAlgebra.realSqrtHom 2 (by norm_num))
        (g.val : ℍ[QuadraticAlgebra ℚ 2 0]).re) /
      (1 - (QuadraticAlgebra.realSqrtHom 2 (by norm_num))
        (g.val : ℍ[QuadraticAlgebra ℚ 2 0]).re)) = _
    have h := congrArg (QuadraticAlgebra.realSqrtHom 2 (by norm_num))
      BinaryOctahedral.cayley_sum
    simpa only [map_sum, map_div₀, map_add, map_sub, map_one, map_ofNat] using h
  rw [hsum]
  norm_num

open scoped Classical in
/-- The actual nonidentity matrix contributions sum to -242/3. -/
theorem binaryOctahedral_matrix_sum :
    (∑ g ∈ Finset.univ.erase (1 : BinaryOctahedral.Group),
      rotationCotProduct (standardMatrix
        (quaternionRightAction (BinaryOctahedral.representation g)).toLinearEquiv.toLinearMap)) =
      -242 / 3 := by
  have h := cotangentDefect_binaryOctahedral
  unfold cotangentDefect at h
  rw [BinaryOctahedral.card] at h
  norm_num only [Nat.cast_ofNat, MonoidHom.comp_apply] at h
  linarith

/-- Actual spectral eta of the binary octahedral quotient. -/
theorem etaEvenReal_binaryOctahedral :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp BinaryOctahedral.representation)
        (det_quaternionRightAction_comp BinaryOctahedral.representation)
        (quaternionRightAction_comp_free _ BinaryOctahedral.representation_injective))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp BinaryOctahedral.representation)
        (det_quaternionRightAction_comp BinaryOctahedral.representation)
        (quaternionRightAction_comp_free _
          BinaryOctahedral.representation_injective)).orientation =
      121 / 72 := by
  rw [etaEvenReal_eq_rightQuaternionEta _ BinaryOctahedral.representation_injective,
    rightQuaternionEta_binaryOctahedral]
  norm_num

/-- Actual reduced spectral eta of the binary octahedral quotient. -/
theorem reducedEtaEvenReal_binaryOctahedral :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp BinaryOctahedral.representation)
        (det_quaternionRightAction_comp BinaryOctahedral.representation)
        (quaternionRightAction_comp_free _ BinaryOctahedral.representation_injective))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp BinaryOctahedral.representation)
        (det_quaternionRightAction_comp BinaryOctahedral.representation)
        (quaternionRightAction_comp_free _
          BinaryOctahedral.representation_injective)).orientation =
      193 / 144 := by
  rw [reducedEtaEvenReal_eq_rightQuaternionEta _ BinaryOctahedral.representation_injective,
    rightQuaternionEta_binaryOctahedral]
  norm_num

/-- Actual opposite spectral eta of the binary octahedral quotient. -/
theorem etaEvenReal_opposite_binaryOctahedral :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp BinaryOctahedral.representation)
        (det_quaternionRightAction_comp BinaryOctahedral.representation)
        (quaternionRightAction_comp_free _ BinaryOctahedral.representation_injective))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp BinaryOctahedral.representation)
        (det_quaternionRightAction_comp BinaryOctahedral.representation)
        (quaternionRightAction_comp_free _
          BinaryOctahedral.representation_injective)).orientation.opposite =
      -121 / 72 := by
  rw [etaEvenReal_opposite_eq_rightQuaternionEta _ BinaryOctahedral.representation_injective,
    rightQuaternionEta_binaryOctahedral]
  norm_num

/-- Actual opposite reduced spectral eta of the binary octahedral quotient. -/
theorem reducedEtaEvenReal_opposite_binaryOctahedral :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp BinaryOctahedral.representation)
        (det_quaternionRightAction_comp BinaryOctahedral.representation)
        (quaternionRightAction_comp_free _ BinaryOctahedral.representation_injective))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp BinaryOctahedral.representation)
        (det_quaternionRightAction_comp BinaryOctahedral.representation)
        (quaternionRightAction_comp_free _
          BinaryOctahedral.representation_injective)).orientation.opposite =
      -49 / 144 := by
  rw [reducedEtaEvenReal_opposite_eq_rightQuaternionEta _
    BinaryOctahedral.representation_injective,
    rightQuaternionEta_binaryOctahedral]
  norm_num

end RicciFlow.EtaSignature
