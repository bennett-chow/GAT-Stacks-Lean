/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.AlternativeLinkedSpectral

/-! # Exact canonical eta regressions for both alternative quaternion characters -/

namespace RicciFlow.EtaSignature

/-- Exact canonical eta at parameters `(1, 2)`, for either alternative character. -/
theorem alternativeLinkedEta_one_two (ε : ZMod 2) :
    alternativeLinkedEta 1 2 (by decide +kernel) ε (by decide +kernel) = 3 / 4 := by
  rw [alternativeLinkedEta_eq_fast 1 2 _ ε (by decide +kernel)]
  decide +kernel

/-- Exact canonical eta at parameters `(1, 4)`, for either alternative character. -/
theorem alternativeLinkedEta_one_four (ε : ZMod 2) :
    alternativeLinkedEta 1 4 (by decide +kernel) ε (by decide +kernel) = 11 / 8 := by
  rw [alternativeLinkedEta_eq_fast 1 4 _ ε (by decide +kernel)]
  decide +kernel

/-- Exact canonical eta at parameters `(3, 2)`, for either alternative character. -/
theorem alternativeLinkedEta_three_two (ε : ZMod 2) :
    alternativeLinkedEta 3 2 (by decide +kernel) ε (by decide +kernel) = 17 / 36 := by
  rw [alternativeLinkedEta_eq_fast 3 2 _ ε (by decide +kernel)]
  decide +kernel

/-- Exact canonical eta at parameters `(5, 2)`, for either alternative character. -/
theorem alternativeLinkedEta_five_two (ε : ZMod 2) :
    alternativeLinkedEta 5 2 (by decide +kernel) ε (by decide +kernel) = 3 / 20 := by
  rw [alternativeLinkedEta_eq_fast 5 2 _ ε (by decide +kernel)]
  decide +kernel

/-- Exact canonical eta at parameters `(3, 4)`, for either alternative character. -/
theorem alternativeLinkedEta_three_four (ε : ZMod 2) :
    alternativeLinkedEta 3 4 (by decide +kernel) ε (by decide +kernel) = 17 / 72 := by
  rw [alternativeLinkedEta_eq_fast 3 4 _ ε (by decide +kernel)]
  decide +kernel

/-- Exact canonical eta at parameters `(5, 4)`, for either alternative character. -/
theorem alternativeLinkedEta_five_four (ε : ZMod 2) :
    alternativeLinkedEta 5 4 (by decide +kernel) ε (by decide +kernel) = 43 / 40 := by
  rw [alternativeLinkedEta_eq_fast 5 4 _ ε (by decide +kernel)]
  decide +kernel

/-- Exact canonical eta at parameters `(5, 6)`, for either alternative character. -/
theorem alternativeLinkedEta_five_six (ε : ZMod 2) :
    alternativeLinkedEta 5 6 (by decide +kernel) ε (by decide +kernel) = -71 / 180 := by
  rw [alternativeLinkedEta_eq_fast 5 6 _ ε (by decide +kernel)]
  decide +kernel

/-- Exact canonical eta at parameters `(9, 2)`, for either alternative character. -/
theorem alternativeLinkedEta_nine_two (ε : ZMod 2) :
    alternativeLinkedEta 9 2 (by decide +kernel) ε (by decide +kernel) = -55 / 108 := by
  rw [alternativeLinkedEta_eq_fast 9 2 _ ε (by decide +kernel)]
  decide +kernel

end RicciFlow.EtaSignature
