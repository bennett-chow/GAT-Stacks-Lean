/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowStarDim

/-! # The space-time glue over its gluing child alone

The dimension child of `limitRowSpacetimeGlueAlong_of_children` is proved (`limitRowStarDim`), so
the glue `LimitRowSpacetimeGlueAlongStatement` rests only on the gluing child
`LimitRowSpacetimeGlueMapsStatement`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The space-time glue**, over the gluing child. -/
theorem limitRowSpacetimeGlueAlong_of_maps (hmaps : LimitRowSpacetimeGlueMapsStatement.{u} E) :
    LimitRowSpacetimeGlueAlongStatement.{u} E :=
  limitRowSpacetimeGlueAlong_of_children limitRowStarDim hmaps

end RicciFlow.Bamler.Structure
