/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.RightQuaternionEta

/-! # Cyclic and binary-dihedral families

The actual representations and trigonometric defect formulas are the pinned
upstream ones. New fixed-weight certificates connect them to executable arithmetic
and the independently defined spectral invariant. Parameters are nonzero; m=1
in the binary-dihedral notation is the degenerate cyclic group C4.
-/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

/-- Exact rational evaluator for the full cyclic parameter family. -/
theorem rightQuaternionEta_cyclic (n : ℕ) [NeZero n] :
    rightQuaternionEta (Multiplicative (ZMod n)) = ((n : ℚ) - 1) * ((n : ℚ) - 2) / (3 * n) := by
  apply Rat.cast_injective (α := ℝ)
  rw [rightQuaternionEta_eq_cotangentDefect (cyclicRep n) (cyclicRep_injective n),
    cotangentDefect_cyclic]
  push_cast
  rfl

/-- The actual cyclic spectral family formula. -/
theorem etaEvenReal_cyclic_family (n : ℕ) [NeZero n] :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp (cyclicRep n))
        (det_quaternionRightAction_comp (cyclicRep n))
        (quaternionRightAction_comp_free _ (cyclicRep_injective n)))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp (cyclicRep n))
        (det_quaternionRightAction_comp (cyclicRep n))
        (quaternionRightAction_comp_free _ (cyclicRep_injective n))).orientation =
      (((n : ℝ) - 1) * ((n : ℝ) - 2) / (3 * n)) := by
  rw [etaEvenReal_eq_rightQuaternionEta (cyclicRep n) (cyclicRep_injective n),
    rightQuaternionEta_cyclic]
  push_cast
  rfl

/-- The actual reduced cyclic spectral family formula. -/
theorem reducedEtaEvenReal_cyclic_family (n : ℕ) [NeZero n] :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp (cyclicRep n))
        (det_quaternionRightAction_comp (cyclicRep n))
        (quaternionRightAction_comp_free _ (cyclicRep_injective n)))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp (cyclicRep n))
        (det_quaternionRightAction_comp (cyclicRep n))
        (quaternionRightAction_comp_free _ (cyclicRep_injective n))).orientation =
      ((((n : ℝ) - 1) * ((n : ℝ) - 2) / (3 * n)) + 1) / 2 := by
  rw [reducedEtaEvenReal_eq_rightQuaternionEta (cyclicRep n) (cyclicRep_injective n),
    rightQuaternionEta_cyclic]
  push_cast
  rfl

/-- The actual opposite cyclic spectral family formula. -/
theorem etaEvenReal_opposite_cyclic_family (n : ℕ) [NeZero n] :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp (cyclicRep n))
        (det_quaternionRightAction_comp (cyclicRep n))
        (quaternionRightAction_comp_free _ (cyclicRep_injective n)))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp (cyclicRep n))
        (det_quaternionRightAction_comp (cyclicRep n))
        (quaternionRightAction_comp_free _ (cyclicRep_injective n))).orientation.opposite =
      -(((n : ℝ) - 1) * ((n : ℝ) - 2) / (3 * n)) := by
  rw [etaEvenReal_opposite_eq_rightQuaternionEta (cyclicRep n) (cyclicRep_injective n),
    rightQuaternionEta_cyclic]
  push_cast
  rfl

/-- The actual opposite reduced cyclic spectral family formula. -/
theorem reducedEtaEvenReal_opposite_cyclic_family (n : ℕ) [NeZero n] :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp (cyclicRep n))
        (det_quaternionRightAction_comp (cyclicRep n))
        (quaternionRightAction_comp_free _ (cyclicRep_injective n)))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp (cyclicRep n))
        (det_quaternionRightAction_comp (cyclicRep n))
        (quaternionRightAction_comp_free _ (cyclicRep_injective n))).orientation.opposite =
      (1 - (((n : ℝ) - 1) * ((n : ℝ) - 2) / (3 * n))) / 2 := by
  rw [reducedEtaEvenReal_opposite_eq_rightQuaternionEta (cyclicRep n) (cyclicRep_injective n),
    rightQuaternionEta_cyclic]
  push_cast
  rfl

/-- Exact rational evaluator for the full binaryDihedral parameter family. -/
theorem rightQuaternionEta_binaryDihedral (n : ℕ) [NeZero n] :
    rightQuaternionEta (QuaternionGroup n) = (2 * (n : ℚ)^2 + 1) / (6 * n) := by
  apply Rat.cast_injective (α := ℝ)
  rw [rightQuaternionEta_eq_cotangentDefect (binaryDihedralRep n) (binaryDihedralRep_injective n),
    cotangentDefect_binaryDihedral]
  push_cast
  rfl

/-- The actual binaryDihedral spectral family formula. -/
theorem etaEvenReal_binaryDihedral_family (n : ℕ) [NeZero n] :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp (binaryDihedralRep n))
        (det_quaternionRightAction_comp (binaryDihedralRep n))
        (quaternionRightAction_comp_free _ (binaryDihedralRep_injective n)))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp (binaryDihedralRep n))
        (det_quaternionRightAction_comp (binaryDihedralRep n))
        (quaternionRightAction_comp_free _ (binaryDihedralRep_injective n))).orientation =
      ((2 * (n : ℝ)^2 + 1) / (6 * n)) := by
  rw [etaEvenReal_eq_rightQuaternionEta
    (binaryDihedralRep n) (binaryDihedralRep_injective n),
    rightQuaternionEta_binaryDihedral]
  push_cast
  rfl

/-- The actual reduced binaryDihedral spectral family formula. -/
theorem reducedEtaEvenReal_binaryDihedral_family (n : ℕ) [NeZero n] :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp (binaryDihedralRep n))
        (det_quaternionRightAction_comp (binaryDihedralRep n))
        (quaternionRightAction_comp_free _ (binaryDihedralRep_injective n)))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp (binaryDihedralRep n))
        (det_quaternionRightAction_comp (binaryDihedralRep n))
        (quaternionRightAction_comp_free _ (binaryDihedralRep_injective n))).orientation =
      (((2 * (n : ℝ)^2 + 1) / (6 * n)) + 1) / 2 := by
  rw [reducedEtaEvenReal_eq_rightQuaternionEta
    (binaryDihedralRep n) (binaryDihedralRep_injective n),
    rightQuaternionEta_binaryDihedral]
  push_cast
  rfl

/-- The actual opposite binaryDihedral spectral family formula. -/
theorem etaEvenReal_opposite_binaryDihedral_family (n : ℕ) [NeZero n] :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp (binaryDihedralRep n))
        (det_quaternionRightAction_comp (binaryDihedralRep n))
        (quaternionRightAction_comp_free _ (binaryDihedralRep_injective n)))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp (binaryDihedralRep n))
        (det_quaternionRightAction_comp (binaryDihedralRep n))
        (quaternionRightAction_comp_free _ (binaryDihedralRep_injective n))).orientation.opposite =
      -((2 * (n : ℝ)^2 + 1) / (6 * n)) := by
  rw [etaEvenReal_opposite_eq_rightQuaternionEta
    (binaryDihedralRep n) (binaryDihedralRep_injective n),
    rightQuaternionEta_binaryDihedral]
  push_cast
  rfl

/-- The actual opposite reduced binaryDihedral spectral family formula. -/
theorem reducedEtaEvenReal_opposite_binaryDihedral_family (n : ℕ) [NeZero n] :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp (binaryDihedralRep n))
        (det_quaternionRightAction_comp (binaryDihedralRep n))
        (quaternionRightAction_comp_free _ (binaryDihedralRep_injective n)))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp (binaryDihedralRep n))
        (det_quaternionRightAction_comp (binaryDihedralRep n))
        (quaternionRightAction_comp_free _ (binaryDihedralRep_injective n))).orientation.opposite =
      (1 - ((2 * (n : ℝ)^2 + 1) / (6 * n))) / 2 := by
  rw [reducedEtaEvenReal_opposite_eq_rightQuaternionEta
    (binaryDihedralRep n) (binaryDihedralRep_injective n),
    rightQuaternionEta_binaryDihedral]
  push_cast
  rfl

end RicciFlow.EtaSignature
