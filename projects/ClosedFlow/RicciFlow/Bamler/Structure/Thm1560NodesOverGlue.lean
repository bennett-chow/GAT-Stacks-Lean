/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGlueAlongTendstoStar
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsClosed
import RicciFlow.Bamler.Structure.Thm1560RicciFlatAssembly
import RicciFlow.Bamler.Structure.Thm1560KernelTimeDerivProof
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusDeathProof

/-! # The Theorem 15.60 nodes of worldline completeness, over their open leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
proof, l.5482–5519, and the proof of `Thm_limit_from_almost_cone`, l.5826–5829.

Add-only compositions of proved glue.

* `thm1560RicciFlat_of_glueCore`: `Thm1560RicciFlatStatement E` over the gluing core with point
  convergence `LimitRowGlueMapsCoreTendstoStatement' E` only (the worldline floor child is
  `limitRowGlueFloorsWorldline`; `ℛ ⊆ ℛ*` is `limitRowRegularStar`).
* `thm1560KernelIdentity_of_glueCore`: `Thm1560KernelIdentityStatement E` over the same core and
  the weak-form child `Thm1560KernelWeakLeftStatement E` (the paper's display, l.5482–5503).
* `codimTwoRegularWorldlineComplete_of_leaves`: `CodimTwoRegularWorldlineCompleteStatementGen`
  over the core, the weak-form child, `Thm1560RegularSliceStatement E` (`ℛ_s ≠ ∅` for `s < 0`)
  and the source gap `CodimTwoWorldlineEndpointRadiusFloorStatementGen E n`; the death clause
  is `thm1560SlabRadiusDeath`, the translation identity `thm1560KernelTranslation`.
* `codimTwoRegularPointStaticChart_of_leaves`: the static chart child over the same leaves.

`Thm1560SingularSliceNullStatement` (fixed-time nullity) is not used: only its consequence
`Thm1560RegularSliceStatement` is consumed, and it is kept as a leaf.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Gluing along subsequences** over the gluing core with point convergence. -/
theorem limitRowSpacetimeGlueAlong_of_glueCore
    (hcore : LimitRowGlueMapsCoreTendstoStatement'.{u} E) :
    LimitRowSpacetimeGlueAlongStatement.{u} E :=
  limitRowSpacetimeGlueAlong_of_tendsto
    (limitRowSpacetimeGlueAlongTendsto_of_core hcore limitRowGlueFloorsWorldline)

/-- **Theorem 15.60, conclusion (1) (`Ric = 0` on `ℛ_{(a,0)}`)**, over the gluing core. -/
theorem thm1560RicciFlat_of_glueCore (hcore : LimitRowGlueMapsCoreTendstoStatement'.{u} E) :
    Thm1560RicciFlatStatement.{u} E :=
  thm1560RicciFlat_of_glue_star (limitRowSpacetimeGlueAlong_of_glueCore hcore)
    (limitRowRegularStar E)

/-- **Theorem 15.60, conclusion (2) (`eq_K_dt_invariant`)**, over the gluing core and the weak
form `Thm1560KernelWeakLeftStatement`. -/
theorem thm1560KernelIdentity_of_glueCore (hcore : LimitRowGlueMapsCoreTendstoStatement'.{u} E)
    (hW : Thm1560KernelWeakLeftStatement.{u} E) : Thm1560KernelIdentityStatement.{u} E :=
  thm1560KernelIdentity_of_glue (limitRowSpacetimeGlueAlong_of_glueCore hcore)
    (limitRowRegularStar E) (thm1560KernelTimeDeriv_of_weak hW)

/-- **Worldline completeness of the static codimension-two limit, over its open leaves**: the
gluing core, the weak kernel form, `ℛ_s ≠ ∅` for `s < 0`, and the endpoint radius floor (a
source gap). -/
theorem codimTwoRegularWorldlineComplete_of_leaves {n : ℕ}
    (hcore : LimitRowGlueMapsCoreTendstoStatement'.{u} E)
    (hW : Thm1560KernelWeakLeftStatement.{u} E)
    (hreg : Thm1560RegularSliceStatement.{u} E)
    (hfloor : CodimTwoWorldlineEndpointRadiusFloorStatementGen.{u} E n) :
    CodimTwoRegularWorldlineCompleteStatementGen.{u} E n :=
  codimTwoRegularWorldlineComplete_of_children (thm1560RicciFlat_of_glueCore hcore)
    (thm1560KernelIdentity_of_glueCore hcore hW)
    (thm1560NoEarlyDeath_of_children thm1560KernelTranslation hreg)
    (codimTwoWorldlineBackward_of_radiusFloor hfloor)
    (codimTwoWorldlineForwardDeath_of_radiusFloor hfloor thm1560SlabRadiusDeath)

/-- **The static chart child over the same open leaves.** -/
theorem codimTwoRegularPointStaticChart_of_leaves {n : ℕ}
    (hcore : LimitRowGlueMapsCoreTendstoStatement'.{u} E)
    (hW : Thm1560KernelWeakLeftStatement.{u} E)
    (hreg : Thm1560RegularSliceStatement.{u} E)
    (hfloor : CodimTwoWorldlineEndpointRadiusFloorStatementGen.{u} E n) :
    CodimTwoRegularPointStaticChartStatementGen.{u} E n :=
  codimTwoRegularPointStaticChart_of_worldlineComplete
    (codimTwoRegularWorldlineComplete_of_leaves hcore hW hreg hfloor)

end RicciFlow.Bamler.Structure
