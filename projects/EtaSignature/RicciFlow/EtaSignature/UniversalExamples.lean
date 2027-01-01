/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CyclicChoice
import RicciFlow.EtaSignature.QuaternionExamples
import RicciFlow.EtaSignature.UniversalEta
import RicciFlow.EtaSignature.LensCertificates
import RicciFlow.NumberTheory.DedekindSum.PrimitiveValues

/-!
# Exact regressions through canonical subgroup enumeration

Each rational equality below reduces the new executable evaluator in the Lean
kernel. The geometric consumers use the independently proved certificate family
and retain the actual quotient geometry and spectral definition.
-/

namespace RicciFlow.EtaSignature

open IndexTheory

/-- The unequal lens weight two modulo seven, with its explicit inverse four. -/
def lensUnitTwoSeven : (ZMod 7)ˣ := ⟨2, 4, by decide +kernel, by decide +kernel⟩

/-- The composite-order lens weight five modulo twelve, which is its own inverse. -/
def lensUnitFiveTwelve : (ZMod 12)ˣ := ⟨5, 5, by decide +kernel, by decide +kernel⟩

theorem rationalEta_lens_one_one : rationalEta (lensCyclicWeights 1 1) = 0 := by
  decide +kernel

theorem rationalEta_lens_two_one : rationalEta (lensCyclicWeights 2 1) = 0 := by
  decide +kernel

theorem rationalEta_lens_three_one : rationalEta (lensCyclicWeights 3 1) = -2 / 9 := by
  decide +kernel

theorem rationalEta_lens_seven_two :
    rationalEta (lensCyclicWeights 7 lensUnitTwoSeven) = -2 / 7 := by
  decide +kernel

theorem rationalEta_lens_twelve_five :
    rationalEta (lensCyclicWeights 12 lensUnitFiveTwelve) = 1 / 18 := by
  decide +kernel

/-- Exact spectral regression through the certified canonical evaluator. -/
theorem etaEvenReal_evaluated_lens_one_one :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 1 (1 : (ZMod 1)ˣ))
          (det_lensAction 1 (1 : (ZMod 1)ˣ))
          (lensAction_free 1 (1 : (ZMod 1)ˣ) (1 : (ZMod 1)ˣ).isUnit))
        (orthogonalSphereQuotientManifold (lensAction 1 (1 : (ZMod 1)ˣ))
          (det_lensAction 1 (1 : (ZMod 1)ˣ))
          (lensAction_free 1 (1 : (ZMod 1)ˣ) (1 : (ZMod 1)ˣ).isUnit)).orientation =
      0 := by
  rw [etaEvenReal_eq_rationalEta _ _ _ _ (lensCyclicCertificates 1 (1 : (ZMod 1)ˣ)),
    rationalEta_lens_one_one]
  norm_num

/-- Exact spectral regression through the certified canonical evaluator. -/
theorem reducedEtaEvenReal_evaluated_lens_one_one :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 1 (1 : (ZMod 1)ˣ))
          (det_lensAction 1 (1 : (ZMod 1)ˣ))
          (lensAction_free 1 (1 : (ZMod 1)ˣ) (1 : (ZMod 1)ˣ).isUnit))
        (orthogonalSphereQuotientManifold (lensAction 1 (1 : (ZMod 1)ˣ))
          (det_lensAction 1 (1 : (ZMod 1)ˣ))
          (lensAction_free 1 (1 : (ZMod 1)ˣ) (1 : (ZMod 1)ˣ).isUnit)).orientation =
      1 / 2 := by
  rw [reducedEtaEvenReal_eq_rationalEta _ _ _ _ (lensCyclicCertificates 1 (1 : (ZMod 1)ˣ)),
    rationalEta_lens_one_one]
  norm_num

/-- Exact spectral regression through the certified canonical evaluator. -/
theorem etaEvenReal_evaluated_lens_two_one :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 2 (1 : (ZMod 2)ˣ))
          (det_lensAction 2 (1 : (ZMod 2)ˣ))
          (lensAction_free 2 (1 : (ZMod 2)ˣ) (1 : (ZMod 2)ˣ).isUnit))
        (orthogonalSphereQuotientManifold (lensAction 2 (1 : (ZMod 2)ˣ))
          (det_lensAction 2 (1 : (ZMod 2)ˣ))
          (lensAction_free 2 (1 : (ZMod 2)ˣ) (1 : (ZMod 2)ˣ).isUnit)).orientation =
      0 := by
  rw [etaEvenReal_eq_rationalEta _ _ _ _ (lensCyclicCertificates 2 (1 : (ZMod 2)ˣ)),
    rationalEta_lens_two_one]
  norm_num

/-- Exact spectral regression through the certified canonical evaluator. -/
theorem reducedEtaEvenReal_evaluated_lens_two_one :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 2 (1 : (ZMod 2)ˣ))
          (det_lensAction 2 (1 : (ZMod 2)ˣ))
          (lensAction_free 2 (1 : (ZMod 2)ˣ) (1 : (ZMod 2)ˣ).isUnit))
        (orthogonalSphereQuotientManifold (lensAction 2 (1 : (ZMod 2)ˣ))
          (det_lensAction 2 (1 : (ZMod 2)ˣ))
          (lensAction_free 2 (1 : (ZMod 2)ˣ) (1 : (ZMod 2)ˣ).isUnit)).orientation =
      1 / 2 := by
  rw [reducedEtaEvenReal_eq_rationalEta _ _ _ _ (lensCyclicCertificates 2 (1 : (ZMod 2)ˣ)),
    rationalEta_lens_two_one]
  norm_num

/-- Exact spectral regression through the certified canonical evaluator. -/
theorem etaEvenReal_evaluated_lens_three_one :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 3 (1 : (ZMod 3)ˣ))
          (det_lensAction 3 (1 : (ZMod 3)ˣ))
          (lensAction_free 3 (1 : (ZMod 3)ˣ) (1 : (ZMod 3)ˣ).isUnit))
        (orthogonalSphereQuotientManifold (lensAction 3 (1 : (ZMod 3)ˣ))
          (det_lensAction 3 (1 : (ZMod 3)ˣ))
          (lensAction_free 3 (1 : (ZMod 3)ˣ) (1 : (ZMod 3)ˣ).isUnit)).orientation =
      -2 / 9 := by
  rw [etaEvenReal_eq_rationalEta _ _ _ _ (lensCyclicCertificates 3 (1 : (ZMod 3)ˣ)),
    rationalEta_lens_three_one]
  norm_num

/-- Exact spectral regression through the certified canonical evaluator. -/
theorem reducedEtaEvenReal_evaluated_lens_three_one :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 3 (1 : (ZMod 3)ˣ))
          (det_lensAction 3 (1 : (ZMod 3)ˣ))
          (lensAction_free 3 (1 : (ZMod 3)ˣ) (1 : (ZMod 3)ˣ).isUnit))
        (orthogonalSphereQuotientManifold (lensAction 3 (1 : (ZMod 3)ˣ))
          (det_lensAction 3 (1 : (ZMod 3)ˣ))
          (lensAction_free 3 (1 : (ZMod 3)ˣ) (1 : (ZMod 3)ˣ).isUnit)).orientation =
      7 / 18 := by
  rw [reducedEtaEvenReal_eq_rationalEta _ _ _ _ (lensCyclicCertificates 3 (1 : (ZMod 3)ˣ)),
    rationalEta_lens_three_one]
  norm_num

/-- Exact spectral regression through the certified canonical evaluator. -/
theorem etaEvenReal_opposite_evaluated_lens_three_one :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 3 (1 : (ZMod 3)ˣ))
          (det_lensAction 3 (1 : (ZMod 3)ˣ))
          (lensAction_free 3 (1 : (ZMod 3)ˣ) (1 : (ZMod 3)ˣ).isUnit))
        (orthogonalSphereQuotientManifold (lensAction 3 (1 : (ZMod 3)ˣ))
          (det_lensAction 3 (1 : (ZMod 3)ˣ))
          (lensAction_free 3 (1 : (ZMod 3)ˣ) (1 : (ZMod 3)ˣ).isUnit)).orientation.opposite =
      2 / 9 := by
  rw [etaEvenReal_opposite_eq_rationalEta _ _ _ _ (lensCyclicCertificates 3 (1 : (ZMod 3)ˣ)),
    rationalEta_lens_three_one]
  norm_num

/-- Exact spectral regression through the certified canonical evaluator. -/
theorem reducedEtaEvenReal_opposite_evaluated_lens_three_one :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 3 (1 : (ZMod 3)ˣ))
          (det_lensAction 3 (1 : (ZMod 3)ˣ))
          (lensAction_free 3 (1 : (ZMod 3)ˣ) (1 : (ZMod 3)ˣ).isUnit))
        (orthogonalSphereQuotientManifold (lensAction 3 (1 : (ZMod 3)ˣ))
          (det_lensAction 3 (1 : (ZMod 3)ˣ))
          (lensAction_free 3 (1 : (ZMod 3)ˣ) (1 : (ZMod 3)ˣ).isUnit)).orientation.opposite =
      11 / 18 := by
  rw [reducedEtaEvenReal_opposite_eq_rationalEta _ _ _ _
    (lensCyclicCertificates 3 (1 : (ZMod 3)ˣ)),
    rationalEta_lens_three_one]
  norm_num

/-- Exact spectral regression through the certified canonical evaluator. -/
theorem etaEvenReal_evaluated_lens_seven_two :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 7 lensUnitTwoSeven)
          (det_lensAction 7 lensUnitTwoSeven)
          (lensAction_free 7 lensUnitTwoSeven lensUnitTwoSeven.isUnit))
        (orthogonalSphereQuotientManifold (lensAction 7 lensUnitTwoSeven)
          (det_lensAction 7 lensUnitTwoSeven)
          (lensAction_free 7 lensUnitTwoSeven lensUnitTwoSeven.isUnit)).orientation =
      -2 / 7 := by
  rw [etaEvenReal_eq_rationalEta _ _ _ _ (lensCyclicCertificates 7 lensUnitTwoSeven),
    rationalEta_lens_seven_two]
  norm_num

/-- Exact spectral regression through the certified canonical evaluator. -/
theorem reducedEtaEvenReal_evaluated_lens_seven_two :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 7 lensUnitTwoSeven)
          (det_lensAction 7 lensUnitTwoSeven)
          (lensAction_free 7 lensUnitTwoSeven lensUnitTwoSeven.isUnit))
        (orthogonalSphereQuotientManifold (lensAction 7 lensUnitTwoSeven)
          (det_lensAction 7 lensUnitTwoSeven)
          (lensAction_free 7 lensUnitTwoSeven lensUnitTwoSeven.isUnit)).orientation =
      5 / 14 := by
  rw [reducedEtaEvenReal_eq_rationalEta _ _ _ _ (lensCyclicCertificates 7 lensUnitTwoSeven),
    rationalEta_lens_seven_two]
  norm_num

/-- Exact spectral regression through the certified canonical evaluator. -/
theorem etaEvenReal_opposite_evaluated_lens_seven_two :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 7 lensUnitTwoSeven)
          (det_lensAction 7 lensUnitTwoSeven)
          (lensAction_free 7 lensUnitTwoSeven lensUnitTwoSeven.isUnit))
        (orthogonalSphereQuotientManifold (lensAction 7 lensUnitTwoSeven)
          (det_lensAction 7 lensUnitTwoSeven)
          (lensAction_free 7 lensUnitTwoSeven lensUnitTwoSeven.isUnit)).orientation.opposite =
      2 / 7 := by
  rw [etaEvenReal_opposite_eq_rationalEta _ _ _ _ (lensCyclicCertificates 7 lensUnitTwoSeven),
    rationalEta_lens_seven_two]
  norm_num

/-- Exact spectral regression through the certified canonical evaluator. -/
theorem reducedEtaEvenReal_opposite_evaluated_lens_seven_two :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 7 lensUnitTwoSeven)
          (det_lensAction 7 lensUnitTwoSeven)
          (lensAction_free 7 lensUnitTwoSeven lensUnitTwoSeven.isUnit))
        (orthogonalSphereQuotientManifold (lensAction 7 lensUnitTwoSeven)
          (det_lensAction 7 lensUnitTwoSeven)
          (lensAction_free 7 lensUnitTwoSeven lensUnitTwoSeven.isUnit)).orientation.opposite =
      9 / 14 := by
  rw [reducedEtaEvenReal_opposite_eq_rationalEta _ _ _ _
    (lensCyclicCertificates 7 lensUnitTwoSeven),
    rationalEta_lens_seven_two]
  norm_num

/-- Exact spectral regression through the certified canonical evaluator. -/
theorem etaEvenReal_evaluated_lens_twelve_five :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 12 lensUnitFiveTwelve)
          (det_lensAction 12 lensUnitFiveTwelve)
          (lensAction_free 12 lensUnitFiveTwelve lensUnitFiveTwelve.isUnit))
        (orthogonalSphereQuotientManifold (lensAction 12 lensUnitFiveTwelve)
          (det_lensAction 12 lensUnitFiveTwelve)
          (lensAction_free 12 lensUnitFiveTwelve lensUnitFiveTwelve.isUnit)).orientation =
      1 / 18 := by
  rw [etaEvenReal_eq_rationalEta _ _ _ _ (lensCyclicCertificates 12 lensUnitFiveTwelve),
    rationalEta_lens_twelve_five]
  norm_num

/-- Exact spectral regression through the certified canonical evaluator. -/
theorem reducedEtaEvenReal_evaluated_lens_twelve_five :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 12 lensUnitFiveTwelve)
          (det_lensAction 12 lensUnitFiveTwelve)
          (lensAction_free 12 lensUnitFiveTwelve lensUnitFiveTwelve.isUnit))
        (orthogonalSphereQuotientManifold (lensAction 12 lensUnitFiveTwelve)
          (det_lensAction 12 lensUnitFiveTwelve)
          (lensAction_free 12 lensUnitFiveTwelve lensUnitFiveTwelve.isUnit)).orientation =
      19 / 36 := by
  rw [reducedEtaEvenReal_eq_rationalEta _ _ _ _ (lensCyclicCertificates 12 lensUnitFiveTwelve),
    rationalEta_lens_twelve_five]
  norm_num

/-- An actual plane-swapped certificate family for L(7,2) keeps the same value. -/
theorem rationalEta_lens_seven_two_swapped :
    rationalEta (inverseCyclicWeights (lensCyclicWeights 7 lensUnitTwoSeven)) = -2 / 7 := by
  rw [← rationalEta_swapPlanes _ _ (lensCyclicCertificates 7 lensUnitTwoSeven)]
  exact rationalEta_lens_seven_two

end RicciFlow.EtaSignature
