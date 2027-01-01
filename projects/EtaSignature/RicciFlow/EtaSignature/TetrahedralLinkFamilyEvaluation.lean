/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralLinkFamilyWeights

/-! # Executable rational eta for the general cubic tetrahedral link -/

namespace RicciFlow.EtaSignature

open BinaryTetrahedral.TetrahedralLinkFamily

/-- SF-EXACT on the actual effective quotient, using its executable distinct cyclic carriers. -/
def tetrahedralLinkFamilyEta (n : ℕ) [NeZero n] (hn : Odd n) : ℚ :=
  rationalEta (tetrahedralLinkFamilyWeights n hn)

/-- The general computation is a finite exact rational sum over actual cyclic orders. -/
theorem tetrahedralLinkFamilyEta_eq_orderSum (n : ℕ) [NeZero n] (hn : Odd n) :
    tetrahedralLinkFamilyEta n hn = -4 / (72 * n) *
      (((FiniteCyclicSubgroups.cyclicCarriers (Effective n)).val.map Finset.card).map
        (DedekindSum.primitiveSumRat (6 * n + 1))).sum := by
  unfold tetrahedralLinkFamilyEta tetrahedralLinkFamilyWeights
  rw [rationalEta_uniformCyclicWeights_eq_orderSum _ _ _ (show
    (tetrahedralLinkFamilyUnit n hn : ZMod (72 * n)) = (6 * n + 1 : ℕ) by
      change (6 * n + 1 : ZMod (72 * n)) = _
      push_cast
      rfl)]
  rw [show Fintype.card (Effective n) = 72 * n by
    simpa only [Nat.card_eq_fintype_card] using effective_card n]
  push_cast
  rfl

end RicciFlow.EtaSignature
