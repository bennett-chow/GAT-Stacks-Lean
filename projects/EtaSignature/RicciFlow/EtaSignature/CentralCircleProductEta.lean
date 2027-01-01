/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.CentralCircleProduct
import RicciFlow.EtaSignature.CircleProductEta
import RicciFlow.EtaSignature.ActionEquivalence
import RicciFlow.EtaSignature.UniformTorusCertificates

/-! # Certified evaluation of the actual noncoprime central quotients

The evaluator is the accepted executable odd-product evaluator, on the explicitly
identified finite quotient model. Its equality to the actual descended matrix
defect and spectral eta follows from the proved action commuting equation.
-/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect CentralCyclicQuotient
open scoped Quaternion Matrix

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  (m : ℕ) [NeZero m] (hm : Odd m) (z : G) (hz : z ^ 2 = 1)
  (hc : ∀ g : G, Commute z g)

local notation "C" => (Multiplicative (ZMod (2 * m)) × G) ⧸
  MonoidHom.ker (centralMap m hm z hz hc)

/-- Computational weights on the actual central quotient use the same fixed
CRT unit as its explicitly identified odd-product model. -/
def centralCircleProductWeights (hcop : m.Coprime (Fintype.card G)) : CyclicWeights C :=
  uniformCyclicWeights C (by
    apply dvd_of_eq
    simpa only [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card] using
      Fintype.card_congr (quotientEquiv m hm z hz hc).toEquiv)
    (ZMod.signedCrtUnit hcop)

variable (π : G →* unitary ℍ) (hπz : (π z : ℍ) = -1)
  (hπ : Function.Injective π) (hcop : m.Coprime (Fintype.card G))

/-- Actual oriented cyclic certificates for the descended central quotient;
the quotient equivalence is used only in the proof-side normal forms. -/
noncomputable def centralCircleProductCertificates :
    CyclicCertificates (centralCircleProductAction m hm z hz hc π hπz)
      (centralCircleProductWeights m hm z hz hc hcop) := by
  apply uniformTorusCertificates _
    (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop) _
    (ZMod.signedCrtUnit hcop) rfl
  intro g
  rw [centralCircleProductAction_eq_comp]
  exact exists_circleProduct_torusPower m π hcop (quotientEquiv m hm z hz hc g)

/-- Exact reindexing identifies the intrinsic defect of the actual central quotient. -/
theorem cotangentDefect_centralCircleProductAction :
    cotangentDefect (centralCircleProductAction m hm z hz hc π hπz) =
      cotangentDefect (circleProductAction m π) := by
  rw [centralCircleProductAction_eq_comp]
  exact cotangentDefect_comp_equiv _ _

include hπ in
/-- The accepted executable evaluator computes the actual noncoprime central quotient. -/
theorem circleProductEta_eq_centralCircleProductDefect :
    (circleProductEta m G hcop : ℝ) =
      cotangentDefect (centralCircleProductAction m hm z hz hc π hπz) := by
  rw [cotangentDefect_centralCircleProductAction]
  exact circleProductEta_eq_cotangentDefect m π hπ hcop

/-- The actual etaEvenReal consumer on the descended quotient,
evaluated by its exact finite model. -/
theorem etaEvenReal_centralCircleProduct_eq :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop)).orientation =
      (circleProductEta m G hcop : ℝ) := by
  rw [etaEvenReal_eq_cotangentDefect,
    ← circleProductEta_eq_centralCircleProductDefect m hm z hz hc π hπz hπ hcop]

/-- The actual reducedEtaEvenReal consumer on the descended quotient,
evaluated by its exact finite model. -/
theorem reducedEtaEvenReal_centralCircleProduct_eq :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop)).orientation =
      ((circleProductEta m G hcop : ℝ) + 1) / 2 := by
  rw [reducedEtaEvenReal_eq_cotangentDefect,
    ← circleProductEta_eq_centralCircleProductDefect m hm z hz hc π hπz hπ hcop]

/-- The actual etaEvenReal_opposite consumer on the descended quotient,
evaluated by its exact finite model. -/
theorem etaEvenReal_opposite_centralCircleProduct_eq :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop)).orientation.opposite =
      -(circleProductEta m G hcop : ℝ) := by
  rw [etaEvenReal_opposite_eq_neg_cotangentDefect,
    ← circleProductEta_eq_centralCircleProductDefect m hm z hz hc π hπz hπ hcop]

/-- The actual reducedEtaEvenReal_opposite consumer on the descended quotient,
evaluated by its exact finite model. -/
theorem reducedEtaEvenReal_opposite_centralCircleProduct_eq :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop)).orientation.opposite =
      (1 - (circleProductEta m G hcop : ℝ)) / 2 := by
  rw [reducedEtaEvenReal_opposite_eq_cotangentDefect,
    ← circleProductEta_eq_centralCircleProductDefect m hm z hz hc π hπz hπ hcop]

end RicciFlow.EtaSignature
