/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralCyclicProductEta

/-! # Actual spectral eta of the tetrahedral full-product effective actions -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

variable (n m : ℕ) [NeZero n] [NeZero m]
  (hcop : m.Coprime (Fintype.card BinaryTetrahedral.Group)) (hn : n = m ∨ n = 2 * m)

/-- Real spectral eta of the actual oriented round quotient. -/
theorem etaEvenReal_tetrahedralCyclicProduct_eq_evaluator :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn)).orientation =
      (circleProductEta m BinaryTetrahedral.Group hcop : ℝ) := by
  rw [etaEvenReal_eq_rationalEta _ _ _ _
    (tetrahedralCyclicProductCertificates n m hcop hn),
    rationalEta_tetrahedralCyclicProductWeights]

/-- Reduced real spectral eta of the actual oriented round quotient. -/
theorem reducedEtaEvenReal_tetrahedralCyclicProduct_eq_evaluator :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn)).orientation =
      ((circleProductEta m BinaryTetrahedral.Group hcop : ℝ) + 1) / 2 := by
  rw [reducedEtaEvenReal_eq_rationalEta _ _ _ _
    (tetrahedralCyclicProductCertificates n m hcop hn),
    rationalEta_tetrahedralCyclicProductWeights]

/-- Real spectral eta of the actual oppositely oriented round quotient. -/
theorem etaEvenReal_opposite_tetrahedralCyclicProduct_eq_evaluator :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn)).orientation.opposite =
      -(circleProductEta m BinaryTetrahedral.Group hcop : ℝ) := by
  rw [etaEvenReal_opposite_eq_rationalEta _ _ _ _
    (tetrahedralCyclicProductCertificates n m hcop hn),
    rationalEta_tetrahedralCyclicProductWeights]

/-- Reduced real spectral eta of the actual oppositely oriented round quotient. -/
theorem reducedEtaEvenReal_opposite_tetrahedralCyclicProduct_eq_evaluator :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn)).orientation.opposite =
      (1 - (circleProductEta m BinaryTetrahedral.Group hcop : ℝ)) / 2 := by
  rw [reducedEtaEvenReal_opposite_eq_rationalEta _ _ _ _
    (tetrahedralCyclicProductCertificates n m hcop hn),
    rationalEta_tetrahedralCyclicProductWeights]

/-- Complex spectral eta of the actual oriented round quotient. -/
theorem etaEven_tetrahedralCyclicProduct_eq_evaluator :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn)).orientation =
      (circleProductEta m BinaryTetrahedral.Group hcop : ℂ) := by
  rw [← etaEvenReal_coe,
    etaEvenReal_tetrahedralCyclicProduct_eq_evaluator n m hcop hn]
  push_cast
  rfl

/-- Reduced complex spectral eta of the actual oriented round quotient. -/
theorem reducedEtaEven_tetrahedralCyclicProduct_eq_evaluator :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn)).orientation =
      ((circleProductEta m BinaryTetrahedral.Group hcop : ℂ) + 1) / 2 := by
  rw [← reducedEtaEvenReal_coe,
    reducedEtaEvenReal_tetrahedralCyclicProduct_eq_evaluator n m hcop hn]
  push_cast
  rfl

/-- Complex spectral eta of the actual oppositely oriented round quotient. -/
theorem etaEven_opposite_tetrahedralCyclicProduct_eq_evaluator :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn)).orientation.opposite =
      -(circleProductEta m BinaryTetrahedral.Group hcop : ℂ) := by
  rw [← etaEvenReal_coe,
    etaEvenReal_opposite_tetrahedralCyclicProduct_eq_evaluator n m hcop hn]
  push_cast
  rfl

/-- Reduced complex spectral eta of the actual oppositely oriented round quotient. -/
theorem reducedEtaEven_opposite_tetrahedralCyclicProduct_eq_evaluator :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction n ⊤)
        (det_tetrahedralCyclicAction n ⊤)
        (tetrahedralCyclicProduct_free n m hcop hn)).orientation.opposite =
      (1 - (circleProductEta m BinaryTetrahedral.Group hcop : ℂ)) / 2 := by
  rw [← reducedEtaEvenReal_coe,
    reducedEtaEvenReal_opposite_tetrahedralCyclicProduct_eq_evaluator n m hcop hn]
  push_cast
  rfl

end RicciFlow.EtaSignature
