/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGlueAlongTendstoProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved

/-! # Theorem 9.31 with exhaustion of `ℛ` and part (c), with `ℛ ⊆ ℛ*` plugged in

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (l.5430); Bamler III,
arXiv:2009.03243v2, Theorem 15.45(c)′ and l.5017.

`limitRowSpacetimeGlueAlongTendsto_of_core` discharges the `ℛ ⊆ ℛ*` child of
`limitRowSpacetimeGlueAlongTendsto_of_children` by Lane B's `limitRowRegularStar`
(`LimitRowRegularStarProved.lean`). The remaining children are B's gluing core with point
convergence (`LimitRowGlueMapsCoreTendstoStatement' E`) and B's worldline child
(`LimitRowGlueFloorsWorldlineStatement E`). This is the only module of the route importing
`LimitRowRegularStarProved`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 9.31 with exhaustion of `ℛ` and part (c)**, over B's gluing core with point
convergence and B's worldline child; `ℛ ⊆ ℛ*` is B's `limitRowRegularStar`. -/
theorem limitRowSpacetimeGlueAlongTendsto_of_core
    (hcore : LimitRowGlueMapsCoreTendstoStatement'.{u} E)
    (hW : LimitRowGlueFloorsWorldlineStatement.{u} E) :
    LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
  limitRowSpacetimeGlueAlongTendsto_of_children (limitRowRegularStar E) hcore hW

end RicciFlow.Bamler.Structure
