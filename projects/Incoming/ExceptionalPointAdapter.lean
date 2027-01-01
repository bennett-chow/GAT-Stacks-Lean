/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import OrdinaryP2
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreduction

/-! # Consume the exact #2176 exceptional-point predicate

Use the original incoming declaration, with the same over-base point
carrier and ordinary topology as the compact embedding theorem.
-/

open AlgebraicGeometry.ProjectiveComplexPoints
open DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck

/-- No ordinary topology parameter can be changed at the interface. -/
theorem native_exceptional_input : nativeDiscPointExceptionalInput (@ordinaryTopology) := by
  intro M X _ _ s r p hp hs hr hpj hb hn
  exact ordinary_exceptional_fiber s r p hp hs hr hpj hb hn

end MMPCheck
