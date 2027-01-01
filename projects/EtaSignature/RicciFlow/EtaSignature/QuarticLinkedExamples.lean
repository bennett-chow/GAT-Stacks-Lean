/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.QuarticLinkedSpectral

/-! # Exact canonical eta regressions, uniform in both quartic gluing units -/

namespace RicciFlow.EtaSignature

/-- Exact canonical eta at parameters `(2, 1)`, for either gluing. -/
theorem quarticLinkedEta_two_one (u : (ZMod 4)ˣ) :
    quarticLinkedEta 2 1 (by decide +kernel) u (by decide +kernel) = 1 / 4 := by
  rw [quarticLinkedEta_eq_fast 2 1 _ u (by decide +kernel)]
  decide +kernel

/-- Exact canonical eta at parameters `(2, 3)`, for either gluing. -/
theorem quarticLinkedEta_two_three (u : (ZMod 4)ˣ) :
    quarticLinkedEta 2 3 (by decide +kernel) u (by decide +kernel) = 19 / 36 := by
  rw [quarticLinkedEta_eq_fast 2 3 _ u (by decide +kernel)]
  decide +kernel

/-- Exact canonical eta at parameters `(2, 5)`, for either gluing. -/
theorem quarticLinkedEta_two_five (u : (ZMod 4)ˣ) :
    quarticLinkedEta 2 5 (by decide +kernel) u (by decide +kernel) = 17 / 20 := by
  rw [quarticLinkedEta_eq_fast 2 5 _ u (by decide +kernel)]
  decide +kernel

/-- Exact canonical eta at parameters `(4, 9)`, for either gluing. -/
theorem quarticLinkedEta_four_nine (u : (ZMod 4)ˣ) :
    quarticLinkedEta 4 9 (by decide +kernel) u (by decide +kernel) = 55 / 216 := by
  rw [quarticLinkedEta_eq_fast 4 9 _ u (by decide +kernel)]
  decide +kernel

/-- Exact canonical eta at parameters `(6, 5)`, for either gluing. -/
theorem quarticLinkedEta_six_five (u : (ZMod 4)ˣ) :
    quarticLinkedEta 6 5 (by decide +kernel) u (by decide +kernel) = 251 / 180 := by
  rw [quarticLinkedEta_eq_fast 6 5 _ u (by decide +kernel)]
  decide +kernel

/-- Exact canonical eta at parameters `(8, 15)`, for either gluing. -/
theorem quarticLinkedEta_eight_fifteen (u : (ZMod 4)ˣ) :
    quarticLinkedEta 8 15 (by decide +kernel) u (by decide +kernel) = 1711 / 720 := by
  rw [quarticLinkedEta_eq_fast 8 15 _ u (by decide +kernel)]
  decide +kernel

/-- Exact canonical eta at parameters `(10, 9)`, for either gluing. -/
theorem quarticLinkedEta_ten_nine (u : (ZMod 4)ˣ) :
    quarticLinkedEta 10 9 (by decide +kernel) u (by decide +kernel) = 1459 / 540 := by
  rw [quarticLinkedEta_eq_fast 10 9 _ u (by decide +kernel)]
  decide +kernel

end RicciFlow.EtaSignature
