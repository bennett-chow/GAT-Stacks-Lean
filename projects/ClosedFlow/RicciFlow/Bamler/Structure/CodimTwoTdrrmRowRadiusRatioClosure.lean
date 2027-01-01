/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioStatic
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioEntropy
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioPoleSelf

/-! # RowRadiusRatio′ over the radial mass child and the flatness of the regular part

`codimTwoTdrrmRowRadiusRatio'_of_radialMass_flat` closes
`CodimTwoTdrrmRowRadiusRatioStatementGen'` over

* `CodimTwoTdrrmRatioRadialMassStatementGen` (open; `eq_intint_bigger_la2` at `-s`), and
* `CodimTwoLimitRegularFlatGen` (the project's flatness statement for `ℛ` below the top,
  `Thm_limit_from_strong_splitting`, lines 5896–5897),

with the entropy floor, transport and pole-selfsimilarity children proved
(`codimTwoTdrrmRatioEntropyFloor`, `codimTwoTdrrmRatioTransport`,
`codimTwoTdrrmRatioPoleSelfsimilarScale`) and the staticity child proved over the flatness
(`codimTwoTdrrmRatioStatic_of_limitRegularFlat`).
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **RowRadiusRatio′ over the radial mass child and the flatness of the regular part.** -/
theorem codimTwoTdrrmRowRadiusRatio'_of_radialMass_flat {n : ℕ}
    (hmass : CodimTwoTdrrmRatioRadialMassStatementGen.{u} E n)
    (hF : CodimTwoLimitRegularFlatGen.{u} E n) :
    CodimTwoTdrrmRowRadiusRatioStatementGen'.{u} E n :=
  codimTwoTdrrmRowRadiusRatio'_of_leaves codimTwoTdrrmRatioEntropyFloor
    (codimTwoTdrrmRatioStatic_of_limitRegularFlat hF) codimTwoTdrrmRatioTransport hmass
    codimTwoTdrrmRatioPoleSelfsimilarScale

end RicciFlow.Bamler.Structure
