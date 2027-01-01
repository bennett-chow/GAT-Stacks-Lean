/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CircleProductCertificates
import RicciFlow.EtaSignature.UniversalEta

/-! # Rational evaluation of faithful mixed circle/quaternion actions -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect
open scoped Quaternion

/-- Executable eta algorithm for a finite group admitting a faithful mixed circle/quaternion action.
The correctness theorem takes the actual faithful realization as input. -/
def circleProductEta (m : ℕ) [NeZero m] (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] (hcop : m.Coprime (Fintype.card G)) : ℚ :=
  rationalEta (circleProductWeights m G hcop)

/-- The same evaluator as an ordinary finite sum of primitive Dedekind contributions.
This arithmetic identity removes dependent unit casts without changing the algorithm. -/
private theorem circleProductEta_eq_sum (m : ℕ) [NeZero m] (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] (hcop : m.Coprime (Fintype.card G)) :
    circleProductEta m G hcop = -4 / (m * Fintype.card G) *
      ∑ s ∈ FiniteCyclicSubgroups.cyclicCarriers (Multiplicative (ZMod m) × G),
        DedekindSum.primitiveSumRat (ZMod.signedCrtExponent hcop) s.card := by
  unfold circleProductEta rationalEta
  simp only [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, Nat.cast_mul]
  congr 1
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro s _
  have : NeZero s.val.card := ⟨(FiniteCyclicSubgroups.card_pos s.val s.property).ne'⟩
  apply DedekindSum.primitiveSumRat_congr
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    circleProductWeights_val m G hcop s.val s.property

/-- The fixed CRT weight reduces evaluation to the multiset of actual cyclic-subgroup orders. -/
theorem circleProductEta_eq_orderSum (m : ℕ) [NeZero m] (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] (hcop : m.Coprime (Fintype.card G)) :
    circleProductEta m G hcop = -4 / (m * Fintype.card G) *
      (((FiniteCyclicSubgroups.cyclicCarriers (Multiplicative (ZMod m) × G)).val.map
        Finset.card).map (DedekindSum.primitiveSumRat (ZMod.signedCrtExponent hcop))).sum := by
  rw [circleProductEta_eq_sum]
  simp only [Finset.sum, Multiset.map_map, Function.comp_def]

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  (m : ℕ) [NeZero m] (π : G →* unitary ℍ) (hπ : Function.Injective π)
  (hcop : m.Coprime (Fintype.card G))

include hπ hcop

/-- The executable mixed-action evaluator equals the actual matrix defect. -/
theorem circleProductEta_eq_cotangentDefect :
    (circleProductEta m G hcop : ℝ) = cotangentDefect (circleProductAction m π) :=
  rationalEta_eq_cotangentDefect _ _ (circleProductCertificates m π hπ hcop)

/-- Actual spectral eta, with certificates produced internally. -/
theorem etaEvenReal_eq_circleProductEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (circleProductAction m π)
        (det_circleProductAction m π) (circleProductAction_free m π hπ hcop))
      (orthogonalSphereQuotientManifold (circleProductAction m π)
        (det_circleProductAction m π) (circleProductAction_free m π hπ hcop)).orientation =
      (circleProductEta m G hcop : ℝ) :=
  etaEvenReal_eq_rationalEta _ _ _ _ (circleProductCertificates m π hπ hcop)

/-- Actual reduced spectral eta, with certificates produced internally. -/
theorem reducedEtaEvenReal_eq_circleProductEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (circleProductAction m π)
        (det_circleProductAction m π) (circleProductAction_free m π hπ hcop))
      (orthogonalSphereQuotientManifold (circleProductAction m π)
        (det_circleProductAction m π) (circleProductAction_free m π hπ hcop)).orientation =
      ((circleProductEta m G hcop : ℝ) + 1) / 2 :=
  reducedEtaEvenReal_eq_rationalEta _ _ _ _ (circleProductCertificates m π hπ hcop)

/-- Actual opposite-orientation spectral eta, with certificates produced internally. -/
theorem etaEvenReal_opposite_eq_circleProductEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (circleProductAction m π)
        (det_circleProductAction m π) (circleProductAction_free m π hπ hcop))
      (orthogonalSphereQuotientManifold (circleProductAction m π)
        (det_circleProductAction m π)
        (circleProductAction_free m π hπ hcop)).orientation.opposite =
      -(circleProductEta m G hcop : ℝ) :=
  etaEvenReal_opposite_eq_rationalEta _ _ _ _ (circleProductCertificates m π hπ hcop)

/-- Actual opposite reduced spectral eta, with certificates produced internally. -/
theorem reducedEtaEvenReal_opposite_eq_circleProductEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (circleProductAction m π)
        (det_circleProductAction m π) (circleProductAction_free m π hπ hcop))
      (orthogonalSphereQuotientManifold (circleProductAction m π)
        (det_circleProductAction m π)
        (circleProductAction_free m π hπ hcop)).orientation.opposite =
      (1 - (circleProductEta m G hcop : ℝ)) / 2 :=
  reducedEtaEvenReal_opposite_eq_rationalEta _ _ _ _ (circleProductCertificates m π hπ hcop)

end RicciFlow.EtaSignature
