/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowChartScalarProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioOnRoute

/-! # One scalar-flatness proof for both Tdrrm trees

`CodimTwoTdrrmRatioSliceScalarFlatStatementGen` (every `s > 0`) implies
`CodimTwoTdrrmSliceScalarFlatStatementGen` (`a ∈ (1, 2)`), so the scalar flatness of the
slices is proved once, in the general form, and both the row staticity (`RowStatic`) and the
ratio staticity (`RatioStatic`) rest on it.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Slice scalar flatness on `(1, 2)` from the all-times form.** -/
theorem codimTwoTdrrmSliceScalarFlat_of_ratio {n : ℕ}
    (h : CodimTwoTdrrmRatioSliceScalarFlatStatementGen.{u} E n) :
    CodimTwoTdrrmSliceScalarFlatStatementGen.{u} E n :=
  fun hdim Y X htol φ R C hRC a ha z =>
    h hdim Y X htol φ R C hRC a (lt_trans one_pos ha.1) z

/-- **Row staticity over the all-times slice scalar flatness.** -/
theorem codimTwoTdrrmRowStatic_of_ratioSliceFlat {n : ℕ}
    (h : CodimTwoTdrrmRatioSliceScalarFlatStatementGen.{u} E n) :
    CodimTwoTdrrmRowStaticStatementGen.{u} E n :=
  codimTwoTdrrmRowStatic_of_sliceFlat (codimTwoTdrrmSliceScalarFlat_of_ratio h)

end RicciFlow.Bamler.Structure
