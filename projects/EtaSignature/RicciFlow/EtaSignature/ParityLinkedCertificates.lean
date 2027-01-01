/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.ParityLinkedNormalForm
import RicciFlow.EtaSignature.UniformTorusCertificates

/-! # Executable weights and oriented certificates for parity-linked quotients -/

namespace RicciFlow.EtaSignature

open QuaternionGroup.ParityLink IndexTheory.SphericalCotangentDefect

/-- Computational weights on the actual effective quotient, obtained from the
linked CRT unit and each distinct cyclic subgroup's actual cardinality. -/
def parityLinkedWeights (m n : ℕ) [NeZero m] [NeZero n]
    (hcop : (4 * m).Coprime n) : CyclicWeights (Effective m n) :=
  uniformCyclicWeights (Effective m n) (by
    apply dvd_of_eq
    simpa only [Nat.card_eq_fintype_card] using effective_card m n)
    (ZMod.linkedCrtUnit hcop)

/-- Certificates tied to the actual quotient generator matrices, with the
positive frames constructed internally from the pinned quaternion realizations. -/
noncomputable def parityLinkedCertificates (m n : ℕ) [NeZero m] [NeZero n]
    (hm : Even m) (hcop : (4 * m).Coprime n) :
    CyclicCertificates (parityLinkedAction m n) (parityLinkedWeights m n hcop) :=
  uniformTorusCertificates _ (parityLinkedAction_free m n hm hcop) _
    (ZMod.linkedCrtUnit hcop) rfl (exists_parityLinked_torusPower m n hm hcop)

end RicciFlow.EtaSignature
