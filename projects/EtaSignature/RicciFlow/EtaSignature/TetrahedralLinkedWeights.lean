/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.UniformTorusCertificates
import RicciFlow.GroupTheory.Quaternion.TetrahedralLinkCard

/-! # Executable cyclic weights for the C18–T* link -/

namespace RicciFlow.EtaSignature

open BinaryTetrahedral.TetrahedralLink

/-- The uniform torus exponent seven is invertible modulo the actual group order. -/
def tetrahedralLinkedUnit : (ZMod 72)ˣ :=
  ⟨7, 31, by decide +kernel, by decide +kernel⟩

/-- Executable weights on distinct cyclic subgroups of the actual effective quotient. -/
def tetrahedralLinkedWeights : CyclicWeights Effective :=
  uniformCyclicWeights Effective (dvd_of_eq (by
    simpa only [Nat.card_eq_fintype_card] using effective_card)) tetrahedralLinkedUnit

end RicciFlow.EtaSignature
