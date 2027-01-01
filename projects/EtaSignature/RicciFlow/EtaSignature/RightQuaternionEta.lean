/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.RightQuaternionCertificates
import RicciFlow.EtaSignature.UniversalEta

/-! # Rational evaluation of faithful right quaternion actions -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect
open scoped Quaternion

/-- Executable eta algorithm for a finite group admitting a faithful right quaternion action.
The correctness theorem takes the actual faithful realization as input. -/
def rightQuaternionEta (G : Type*) [Group G] [Fintype G] [DecidableEq G] : ℚ :=
  rationalEta (rightQuaternionWeights G)

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  (π : G →* unitary ℍ) (hπ : Function.Injective π)

include hπ

/-- The executable right-quaternion evaluator equals the actual matrix defect. -/
theorem rightQuaternionEta_eq_cotangentDefect :
    (rightQuaternionEta G : ℝ) = cotangentDefect (quaternionRightAction.comp π) :=
  rationalEta_eq_cotangentDefect _ _ (rightQuaternionCertificates π hπ)

/-- Actual spectral eta, with certificates produced internally. -/
theorem etaEvenReal_eq_rightQuaternionEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp π)
        (det_quaternionRightAction_comp π) (quaternionRightAction_comp_free π hπ))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp π)
        (det_quaternionRightAction_comp π) (quaternionRightAction_comp_free π hπ)).orientation =
      (rightQuaternionEta G : ℝ) :=
  etaEvenReal_eq_rationalEta _ _ _ _ (rightQuaternionCertificates π hπ)

/-- Actual reduced spectral eta, with certificates produced internally. -/
theorem reducedEtaEvenReal_eq_rightQuaternionEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp π)
        (det_quaternionRightAction_comp π) (quaternionRightAction_comp_free π hπ))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp π)
        (det_quaternionRightAction_comp π) (quaternionRightAction_comp_free π hπ)).orientation =
      ((rightQuaternionEta G : ℝ) + 1) / 2 :=
  reducedEtaEvenReal_eq_rationalEta _ _ _ _ (rightQuaternionCertificates π hπ)

/-- Actual opposite-orientation spectral eta, with certificates produced internally. -/
theorem etaEvenReal_opposite_eq_rightQuaternionEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp π)
        (det_quaternionRightAction_comp π) (quaternionRightAction_comp_free π hπ))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp π)
        (det_quaternionRightAction_comp π)
        (quaternionRightAction_comp_free π hπ)).orientation.opposite =
      -(rightQuaternionEta G : ℝ) :=
  etaEvenReal_opposite_eq_rationalEta _ _ _ _ (rightQuaternionCertificates π hπ)

/-- Actual opposite reduced spectral eta, with certificates produced internally. -/
theorem reducedEtaEvenReal_opposite_eq_rightQuaternionEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp π)
        (det_quaternionRightAction_comp π) (quaternionRightAction_comp_free π hπ))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp π)
        (det_quaternionRightAction_comp π)
        (quaternionRightAction_comp_free π hπ)).orientation.opposite =
      (1 - (rightQuaternionEta G : ℝ)) / 2 :=
  reducedEtaEvenReal_opposite_eq_rationalEta _ _ _ _ (rightQuaternionCertificates π hπ)

end RicciFlow.EtaSignature
