/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CircleProductEta
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralRealization
import RicciFlow.GroupTheory.CyclicSubgroups.Products

/-! # Exact rational computations for coprime mixed spherical actions -/

namespace RicciFlow.EtaSignature

set_option maxRecDepth 8192 in
/-- The left-trivial product recovers the accepted Q8 eta value. -/
theorem circleProductEta_one_quaternion_two :
    circleProductEta 1 (QuaternionGroup 2) (by decide +kernel) = 3 / 4 := by decide +kernel

set_option maxRecDepth 8192 in
/-- A trivial right factor gives the positive-weight left cyclic action. -/
theorem circleProductEta_three_trivial :
    circleProductEta 3 (Multiplicative (ZMod 1)) (by decide +kernel) = -2 / 9 := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cyclic order-twelve mixed action has the opposite sign to L(12,5). -/
theorem circleProductEta_three_quaternion_one :
    circleProductEta 3 (QuaternionGroup 1) (by decide +kernel) = -1 / 18 := by decide +kernel

set_option maxRecDepth 8192 in
/-- Exact eta of the 24-element C3 by Q8 mixed action. -/
theorem circleProductEta_three_quaternion_two :
    circleProductEta 3 (QuaternionGroup 2) (by decide +kernel) = 17 / 36 := by decide +kernel

set_option maxRecDepth 8192 in
/-- Exact eta of the 40-element C5 by Q8 mixed action. -/
theorem circleProductEta_five_quaternion_two :
    circleProductEta 5 (QuaternionGroup 2) (by decide +kernel) = 3 / 20 := by decide +kernel

set_option maxRecDepth 8192 in
/-- Exact eta of the 60-element C5 by Q12 mixed action. -/
theorem circleProductEta_five_quaternion_three :
    circleProductEta 5 (QuaternionGroup 3) (by decide +kernel) = 19 / 90 := by decide +kernel

set_option maxRecDepth 8192 in
/-- Exact eta of the 120-element C5 by binary tetrahedral mixed action. -/
theorem circleProductEta_five_binaryTetrahedral :
    circleProductEta 5 BinaryTetrahedral.Group (by decide +kernel) = 49 / 180 := by
  rw [circleProductEta_eq_orderSum,
    FiniteCyclicSubgroups.cyclic_orders_five_binaryTetrahedral]
  have hQ : ZMod.signedCrtExponent
      (show Nat.Coprime 5 (Fintype.card BinaryTetrahedral.Group) by decide +kernel) = 71 := by
    decide +kernel
  rw [hQ, BinaryTetrahedral.card]
  decide +kernel

end RicciFlow.EtaSignature
