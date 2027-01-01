/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming proof on original imports.
-/
import CompactLinesConsumer
import ExceptionalPointAdapter

/-! # Both geometric inputs on the same ordinary complex point spaces

Use the two original declarations of the incoming checkpoint. Neither
a topology nor additional facts about the fibers are parameters here.
-/

open AlgebraicGeometry.ProjectiveComplexPoints
open DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck

/-- The geometric requirements of the linear incoming application. -/
theorem original_geometric_interface :
    nativeDiscPointCompactLines (@ordinaryTopology) ∧
      nativeDiscPointExceptionalInput (@ordinaryTopology) :=
  ⟨Projective.ordinary_compact_lines, native_exceptional_input⟩

end MMPCheck
