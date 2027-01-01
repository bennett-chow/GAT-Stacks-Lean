/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.RightQuaternionFamilies
import RicciFlow.EtaSignature.BinaryTetrahedral

/-! # Exact executable regressions for the right-quaternion families -/

namespace RicciFlow.EtaSignature

set_option maxRecDepth 8192 in
/-- Includes the trivial and order-two endpoints and a composite cyclic order. -/
theorem rightQuaternionEta_cyclic_regressions :
    [rightQuaternionEta (Multiplicative (ZMod 1)),
      rightQuaternionEta (Multiplicative (ZMod 2)),
      rightQuaternionEta (Multiplicative (ZMod 3)),
      rightQuaternionEta (Multiplicative (ZMod 4)),
      rightQuaternionEta (Multiplicative (ZMod 12))] =
    [0, 0, 2/9, 1/2, 55/18] := by decide +kernel

set_option maxRecDepth 8192 in
/-- Includes the C4 degeneracy, actual Q8, and three larger binary-dihedral groups. -/
theorem rightQuaternionEta_dihedral_regressions :
    [rightQuaternionEta (QuaternionGroup 1), rightQuaternionEta (QuaternionGroup 2),
      rightQuaternionEta (QuaternionGroup 3), rightQuaternionEta (QuaternionGroup 4),
      rightQuaternionEta (QuaternionGroup 6)] =
    [1/2, 3/4, 19/18, 11/8, 73/36] := by decide +kernel

end RicciFlow.EtaSignature
