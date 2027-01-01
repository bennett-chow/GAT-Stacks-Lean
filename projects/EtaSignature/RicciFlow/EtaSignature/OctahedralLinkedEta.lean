/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.OctahedralLinkedFreeness
import RicciFlow.EtaSignature.OctahedralProductFormula
import RicciFlow.EtaSignature.ActionEquivalence

/-! # Explicit certificates and rational eta for actual octahedral parity links -/

namespace RicciFlow.EtaSignature

open BinaryOctahedral BinaryOctahedral.ParityLink IndexTheory.SphericalCotangentDefect

variable (m : ℕ) [NeZero m] (hcop : m.Coprime 48)

private theorem odd_parameter (k : ℕ) (h : k.Coprime 48) : Odd k :=
  (h.of_dvd_right (by decide : 2 ∣ 48)).odd_of_right

include hcop in
private theorem effective_card_dvd : Fintype.card (Effective m) ∣ m * 48 := by
  apply dvd_of_eq
  rw [← Nat.card_eq_fintype_card, effective_card, ite_eq_left (odd_parameter m hcop)]
  omega

/-- Executable weights on each distinct cyclic subgroup of the actual finite quotient. -/
def octahedralLinkedWeights : CyclicWeights (Effective m) :=
  uniformCyclicWeights (Effective m) (effective_card_dvd m hcop) (ZMod.signedCrtUnit hcop)

/-- Positive generator matrix certificates, produced from the exact action splitting.
Only the finite weights are read by the executable evaluator. -/
noncomputable def octahedralLinkedCertificates :
    CyclicCertificates (octahedralLinkedAction m) (octahedralLinkedWeights m hcop) := by
  apply uniformTorusCertificates _ (octahedralLinkedAction_free m hcop) _
    (ZMod.signedCrtUnit hcop) rfl
  intro g
  rw [octahedralLinkedAction_eq_comp m (odd_parameter m hcop)]
  simpa only [card, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using
    exists_circleProduct_torusPower m representation
    (show m.Coprime (Fintype.card Group) by simpa only [card] using hcop)
    (oddEquiv m (odd_parameter m hcop) g)

/-- The canonical certificate-input rational evaluator on the actual linked quotient. -/
def octahedralLinkedEta : ℚ := rationalEta (octahedralLinkedWeights m hcop)

/-- The executable evaluator computes the independently defined intrinsic matrix defect. -/
theorem octahedralLinkedEta_eq_cotangentDefect :
    (octahedralLinkedEta m hcop : ℝ) = cotangentDefect (octahedralLinkedAction m) :=
  rationalEta_eq_cotangentDefect _ _ (octahedralLinkedCertificates m hcop)

/-- Reindexing by the explicit splitting preserves the actual intrinsic matrix defect. -/
theorem cotangentDefect_octahedralLinked_eq :
    cotangentDefect (octahedralLinkedAction m) =
      (octahedralProductEtaFast m (by simpa only [card] using hcop) : ℝ) := by
  rw [octahedralLinkedAction_eq_comp m (odd_parameter m hcop), cotangentDefect_comp_equiv]
  exact cotangentDefect_octahedralProduct_eq m _

/-- The canonical finite quotient algorithm equals the four exact Dedekind sums. -/
theorem octahedralLinkedEta_eq :
    octahedralLinkedEta m hcop =
      octahedralProductEtaFast m (by simpa only [card] using hcop) := by
  have h := (octahedralLinkedEta_eq_cotangentDefect m hcop).trans
    (cotangentDefect_octahedralLinked_eq m hcop)
  exact_mod_cast h

end RicciFlow.EtaSignature
