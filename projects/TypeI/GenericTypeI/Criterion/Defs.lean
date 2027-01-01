module

public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.SingularityType

/-!
# Shared notation for the proof of Theorem `thm:criterion`

This file fixes the Euclidean model three-space used throughout
`GenericTypeI/Criterion/`: `E3 = ℝ³` and its self model with corners `I3 = 𝓘(ℝ, ℝ³)`.
Both are definitionally equal to the project-wide `BryantSpace` and `ThreeModel`
(`DGExt/Geometry/Flow/RicciFlow/Soliton/Bryant/Defs.lean`), but are written out here so that
every statement of `paper/generic-type-i.tex`, Section 2, can be read on the same model.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI.Criterion

open scoped Manifold

/-- The Euclidean model three-space, definitionally equal to `BryantSpace`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The smooth model with corners of `E3`, definitionally equal to `ThreeModel`. -/
abbrev I3 : ModelWithCorners ℝ E3 E3 := 𝓘(ℝ, E3)

end GenericTypeI.Criterion
