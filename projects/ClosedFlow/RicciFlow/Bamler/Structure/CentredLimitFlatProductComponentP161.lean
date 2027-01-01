/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationChartBetaProof
import RicciFlow.Bamler.Structure.Prop161Proved

/-! # Prop 16.1 supplied to child 7b and to the flat component

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131 (`Prop_eps_reg_codim_2`).
The frozen `CentredLimitFlatProductComponentStatement` (7b) and
`CentredLimitFlatComponentStatement` take Prop 16.1 as the premise
`EpsRegCodimTwoDomainStatement E` of their `∀`, so it cannot be removed from the statements.
Any consumer supplies it with the proved `epsRegCodimTwoDomain` (`Prop161Proved.lean`), as the
V2 chain already does. The two corollaries below are 7b and the parent with that premise
supplied, at every remaining binder.

Closure note: `epsRegCodimTwoDomain`'s constant closure contains `CodimTwoLimitRegularFlatGen`,
`thm1528StarCoverPole`, `NashTransferCoreStatement'`, `limitRowGlueRadiusFloor` and the
working-assumption family (Lane C scan, `FlatProductComponentAudit002`). These corollaries are
therefore kept out of the 7b-1 chain.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 7b with its Prop 16.1 premise supplied** by the proved `epsRegCodimTwoDomain`: the
remaining binders of `CentredLimitFlatProductComponentStatement` hold outright. -/
theorem centredLimitFlatProductComponent_P161 [NeZero (Module.finrank ℝ E)]
    (hprod : CentredLimitFlatProductComponentStatement.{u} E) :
    type_of% (hprod (epsRegCodimTwoDomain.{u} (E := E))) :=
  hprod epsRegCodimTwoDomain

/-- **The flat component with its Prop 16.1 premise supplied** by `epsRegCodimTwoDomain`. -/
theorem centredLimitFlatComponent_P161 [NeZero (Module.finrank ℝ E)]
    (hcomp : CentredLimitFlatComponentStatement.{u} E) :
    type_of% (hcomp (epsRegCodimTwoDomain.{u} (E := E))) :=
  hcomp epsRegCodimTwoDomain

end RicciFlow.Bamler.Structure
