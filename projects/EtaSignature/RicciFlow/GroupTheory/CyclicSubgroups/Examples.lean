/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.CyclicSubgroups.Finite
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-! # Kernel-checked subgroup enumerations, including the quaternion group -/

namespace FiniteCyclicSubgroups

theorem cyclicCarriers_zmod_one : cyclicCarriers (Multiplicative (ZMod 1)) = ∅ := by
  decide +kernel

theorem cyclicCarriers_zmod_three_card :
    (cyclicCarriers (Multiplicative (ZMod 3))).card = 1 := by decide +kernel

theorem powersCarrier_zmod_three_generators :
    powersCarrier (Multiplicative.ofAdd (1 : ZMod 3)) =
      powersCarrier (Multiplicative.ofAdd (2 : ZMod 3)) := by decide +kernel

/-- The central order-two subgroup and all three distinct order-four subgroups. -/
theorem cyclicCarriers_quaternion_two : cyclicCarriers (QuaternionGroup 2) =
    {powersCarrier (.a 2), powersCarrier (.a 3), powersCarrier (.xa 2),
      powersCarrier (.xa 1)} := by decide +kernel

theorem cyclicCarriers_quaternion_two_card : (cyclicCarriers (QuaternionGroup 2)).card = 4 := by
  decide +kernel

theorem powersCarrier_quaternion_central_card :
    (powersCarrier (QuaternionGroup.a 2 : QuaternionGroup 2)).card = 2 := by decide +kernel

theorem powersCarrier_quaternion_i_card :
    (powersCarrier (QuaternionGroup.a 3 : QuaternionGroup 2)).card = 4 := by decide +kernel

theorem powersCarrier_quaternion_j_card :
    (powersCarrier (QuaternionGroup.xa 2 : QuaternionGroup 2)).card = 4 := by decide +kernel

theorem powersCarrier_quaternion_k_card :
    (powersCarrier (QuaternionGroup.xa 1 : QuaternionGroup 2)).card = 4 := by decide +kernel

end FiniteCyclicSubgroups
