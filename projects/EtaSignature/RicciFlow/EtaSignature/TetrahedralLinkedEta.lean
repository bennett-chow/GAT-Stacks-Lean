/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralLinkedCertificates
import RicciFlow.EtaSignature.TetrahedralLinkedEvaluation
import RicciFlow.EtaSignature.UniversalEta

/-! # Actual real and complex signature eta for the C18–T* linked space form

The signature operator, spectral eta, round quotient metric and orientation are
those of the pinned geometric theory. Reduced values retain its kernel dimension
one; reversing orientation preserves this kernel correction.
-/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

/-- The executable evaluator equals the actual intrinsic matrix defect. -/
theorem tetrahedralLinkedEta_eq_cotangentDefect :
    (tetrahedralLinkedEta : ℝ) = cotangentDefect tetrahedralLinkedAction :=
  rationalEta_eq_cotangentDefect _ _ tetrahedralLinkedCertificates

/-- The intrinsic matrix defect has the exact value obtained by cyclic enumeration. -/
theorem cotangentDefect_tetrahedralLinkedAction :
    cotangentDefect tetrahedralLinkedAction = 89 / 108 := by
  rw [← tetrahedralLinkedEta_eq_cotangentDefect, tetrahedralLinkedEta_eq]
  norm_num

/-- Actual real spectral eta, with certificates supplied internally. -/
theorem etaEvenReal_eq_tetrahedralLinkedEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation =
      (tetrahedralLinkedEta : ℝ) :=
  etaEvenReal_eq_rationalEta _ _ _ _ tetrahedralLinkedCertificates

/-- Actual reduced real spectral eta, with certificates supplied internally. -/
theorem reducedEtaEvenReal_eq_tetrahedralLinkedEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation =
      ((tetrahedralLinkedEta : ℝ) + 1) / 2 :=
  reducedEtaEvenReal_eq_rationalEta _ _ _ _ tetrahedralLinkedCertificates

/-- Actual opposite-orientation real spectral eta, with certificates supplied internally. -/
theorem etaEvenReal_opposite_eq_tetrahedralLinkedEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation.opposite =
      -(tetrahedralLinkedEta : ℝ) :=
  etaEvenReal_opposite_eq_rationalEta _ _ _ _ tetrahedralLinkedCertificates

/-- Actual opposite-orientation reduced real spectral eta, with certificates supplied internally. -/
theorem reducedEtaEvenReal_opposite_eq_tetrahedralLinkedEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation.opposite =
      (1 - (tetrahedralLinkedEta : ℝ)) / 2 :=
  reducedEtaEvenReal_opposite_eq_rationalEta _ _ _ _ tetrahedralLinkedCertificates

/-- The independently defined complex spectral invariant has the same real value. -/
theorem etaEven_eq_tetrahedralLinkedEta :
    etaEven
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation =
      (tetrahedralLinkedEta : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_eq_tetrahedralLinkedEta]
  push_cast
  rfl

/-- The independently defined complex spectral invariant has the same real value. -/
theorem reducedEtaEven_eq_tetrahedralLinkedEta :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation =
      ((tetrahedralLinkedEta : ℂ) + 1) / 2 := by
  rw [← reducedEtaEvenReal_coe, reducedEtaEvenReal_eq_tetrahedralLinkedEta]
  push_cast
  rfl

/-- The independently defined complex spectral invariant has the same real value. -/
theorem etaEven_opposite_eq_tetrahedralLinkedEta :
    etaEven
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation.opposite =
      -(tetrahedralLinkedEta : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_opposite_eq_tetrahedralLinkedEta]
  push_cast
  rfl

/-- The independently defined complex spectral invariant has the same real value. -/
theorem reducedEtaEven_opposite_eq_tetrahedralLinkedEta :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation.opposite =
      (1 - (tetrahedralLinkedEta : ℂ)) / 2 := by
  rw [← reducedEtaEvenReal_coe, reducedEtaEvenReal_opposite_eq_tetrahedralLinkedEta]
  push_cast
  rfl

/-- Exact real signature eta of the actual linked quotient. -/
theorem etaEvenReal_tetrahedralLinked :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation =
      89 / 108 := by
  rw [etaEvenReal_eq_tetrahedralLinkedEta, tetrahedralLinkedEta_eq]
  norm_num

/-- Exact reduced real signature eta of the actual linked quotient. -/
theorem reducedEtaEvenReal_tetrahedralLinked :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation =
      197 / 216 := by
  rw [reducedEtaEvenReal_eq_tetrahedralLinkedEta, tetrahedralLinkedEta_eq]
  norm_num

/-- Exact opposite-orientation real signature eta of the actual linked quotient. -/
theorem etaEvenReal_opposite_tetrahedralLinked :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation.opposite =
      -(89 / 108) := by
  rw [etaEvenReal_opposite_eq_tetrahedralLinkedEta, tetrahedralLinkedEta_eq]
  norm_num

/-- Exact opposite-orientation reduced real signature eta of the actual linked quotient. -/
theorem reducedEtaEvenReal_opposite_tetrahedralLinked :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation.opposite =
      19 / 216 := by
  rw [reducedEtaEvenReal_opposite_eq_tetrahedralLinkedEta, tetrahedralLinkedEta_eq]
  norm_num

/-- Exact complex signature eta of the actual linked quotient. -/
theorem etaEven_tetrahedralLinked :
    etaEven
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation =
      89 / 108 := by
  rw [etaEven_eq_tetrahedralLinkedEta, tetrahedralLinkedEta_eq]
  norm_num

/-- Exact reduced complex signature eta of the actual linked quotient. -/
theorem reducedEtaEven_tetrahedralLinked :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation =
      197 / 216 := by
  rw [reducedEtaEven_eq_tetrahedralLinkedEta, tetrahedralLinkedEta_eq]
  norm_num

/-- Exact opposite-orientation complex signature eta of the actual linked quotient. -/
theorem etaEven_opposite_tetrahedralLinked :
    etaEven
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation.opposite =
      -(89 / 108) := by
  rw [etaEven_opposite_eq_tetrahedralLinkedEta, tetrahedralLinkedEta_eq]
  norm_num

/-- Exact opposite-orientation reduced complex signature eta of the actual linked quotient. -/
theorem reducedEtaEven_opposite_tetrahedralLinked :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free)
      (orthogonalSphereQuotientManifold tetrahedralLinkedAction
        det_tetrahedralLinkedAction tetrahedralLinkedAction_free).orientation.opposite =
      19 / 216 := by
  rw [reducedEtaEven_opposite_eq_tetrahedralLinkedEta, tetrahedralLinkedEta_eq]
  norm_num

end RicciFlow.EtaSignature
