/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.CentralCircleProduct
import RicciFlow.LinearAlgebra.Quaternion.CyclicRepPowers
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralCenter

/-! # Exact kernels and image orders of the specified central quotient actions -/

namespace IndexTheory.SphericalCotangentDefect

open CentralCyclicQuotient
open scoped Quaternion

/-- The actual raw representation has exactly the identity and diagonal-sign kernel. -/
theorem circleProductAction_six_quaternion_two_eq_one_iff
    (t : Multiplicative (ZMod 6)) (g : QuaternionGroup 2) :
    circleProductAction 6 (binaryDihedralRep 2) (t, g) = 1 ↔
      (t = 1 ∧ g = 1) ∨
        (t = Multiplicative.ofAdd (3 : ZMod 6) ∧ g = QuaternionGroup.a 2) := by
  change (t, g) ∈ (circleProductAction 6 (binaryDihedralRep 2)).ker ↔ _
  rw [circleProductAction_central_kernel 3 (by decide +kernel) (QuaternionGroup.a 2)
    (by decide +kernel) (by
      change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
      decide +kernel)
    (binaryDihedralRep 2) (binaryDihedralRep_half 2)
    (binaryDihedralRep_injective 2) (by decide +kernel)]
  exact centralMap_eq_one_iff 3 (by decide +kernel) (QuaternionGroup.a 2)
    (by decide +kernel) (by
      change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
      decide +kernel) t g

/-- The actual raw matrix image has order 24, after its diagonal kernel is removed. -/
theorem card_range_circleProductAction_six_quaternion_two :
    Nat.card (circleProductAction 6 (binaryDihedralRep 2)).range = 24 := by
  simpa only [QuaternionGroup.card, Nat.reduceMul] using
    card_range_circleProductAction_central 3 (by decide +kernel) (QuaternionGroup.a 2)
    (by decide +kernel) (by
      change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
      decide +kernel)
    (binaryDihedralRep 2) (binaryDihedralRep_half 2)
    (binaryDihedralRep_injective 2) (by decide +kernel)

/-- The actual raw representation has exactly the identity and diagonal-sign kernel. -/
theorem circleProductAction_ten_binaryTetrahedral_eq_one_iff
    (t : Multiplicative (ZMod 10)) (g : BinaryTetrahedral.Group) :
    circleProductAction 10 (BinaryTetrahedral.representation) (t, g) = 1 ↔
      (t = 1 ∧ g = 1) ∨
        (t = Multiplicative.ofAdd (5 : ZMod 10) ∧ g = BinaryTetrahedral.centralSign) := by
  change (t, g) ∈ (circleProductAction 10 (BinaryTetrahedral.representation)).ker ↔ _
  rw [circleProductAction_central_kernel 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
    (BinaryTetrahedral.centralSign_sq) (BinaryTetrahedral.centralSign_commute)
    (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
    (BinaryTetrahedral.representation_injective) (by decide +kernel)]
  exact centralMap_eq_one_iff 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
    (BinaryTetrahedral.centralSign_sq) (BinaryTetrahedral.centralSign_commute) t g

/-- The actual raw matrix image has order 120, after its diagonal kernel is removed. -/
theorem card_range_circleProductAction_ten_binaryTetrahedral :
    Nat.card (circleProductAction 10 (BinaryTetrahedral.representation)).range = 120 := by
  simpa only [BinaryTetrahedral.card, Nat.reduceMul] using
    card_range_circleProductAction_central 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
    (BinaryTetrahedral.centralSign_sq) (BinaryTetrahedral.centralSign_commute)
    (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
    (BinaryTetrahedral.representation_injective) (by decide +kernel)

end IndexTheory.SphericalCotangentDefect
