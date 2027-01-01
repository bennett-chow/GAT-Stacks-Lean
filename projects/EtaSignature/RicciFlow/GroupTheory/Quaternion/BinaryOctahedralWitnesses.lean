/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedralParity
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedralRealization

/-! # Actual real octahedral witnesses in the two parity classes -/

namespace BinaryOctahedral

open scoped Quaternion

/-- The algebraic central sign is the actual negative real identity. -/
theorem representation_centralSign : (representation centralSign : ℍ) = -1 := by
  rw [representation_coe]
  ext <;> norm_num [centralSign, element, unit, coordinates,
    Quaternion.scalarMap, QuadraticAlgebra.realSqrtHom_apply]

/-- A trace-zero unit in the Hurwitz character class. -/
theorem representation_pureI_re : (representation pureI : ℍ).re = 0 := by
  rw [representation_coe]
  norm_num [pureI, element, unit, coordinates,
    Quaternion.scalarMap, QuadraticAlgebra.realSqrtHom_apply]

/-- A trace-zero unit in the other character class. -/
theorem representation_pureDiagonal_re : (representation pureDiagonal : ℍ).re = 0 := by
  rw [representation_coe]
  norm_num [pureDiagonal, element, unit, coordinates,
    Quaternion.scalarMap, QuadraticAlgebra.realSqrtHom_apply]

/-- The specified third turn has real part minus one half. -/
theorem representation_thirdTurn_re : (representation thirdTurn : ℍ).re = -1 / 2 := by
  rw [representation_coe]
  norm_num [thirdTurn, element, unit, coordinates,
    Quaternion.scalarMap, QuadraticAlgebra.realSqrtHom_apply]

end BinaryOctahedral
