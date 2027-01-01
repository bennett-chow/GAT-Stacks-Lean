/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularStarGood
import RicciFlow.Bamler.Structure.LimitRowWindowStarCoverGood
import RicciFlow.Bamler.Structure.NashRowChartDim
import RicciFlow.Bamler.Structure.NashLocalGaussianAdapterU

/-! # `ℛ ⊆ ℛ*` on limit rows over the small-scale lower bound alone

Bamler III, arXiv:2009.03243v2, Theorem 15.45(c)′ and l.5017 (`Δ = 1`), with Bamler II,
Lemma 9.23. `limitRowRegularStar_of_lowerBound_cover` (`LimitRowRegularStarGood.lean`) takes
`ℛ ⊆ ℛ*` to the primed small-scale lower bound and the general-row cover child, which
`limitRowWindowStarSpaceTimeCoverGood` proves. The lower bound in turn follows from Lane C's
generic chart Gaussian (`nashSmallScaleLowerBound'_of_chartKernelNashLocalU` with the proved
dimension child `nashSmoothSetChartDim'`).
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`ℛ ⊆ ℛ*` on limit rows over the primed small-scale lower bound alone.** -/
theorem limitRowRegularStar_of_lowerBound
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    LimitRowRegularStarStatement.{u} E :=
  limitRowRegularStar_of_lowerBound_cover E hlow limitRowWindowStarSpaceTimeCoverGood

/-- **`ℛ ⊆ ℛ*` on limit rows over Lane C's universe-general chart Gaussian alone.** -/
theorem limitRowRegularStar_of_chartKernelNashLocalU (hK : ChartKernelNashLocalStatementU.{u}) :
    LimitRowRegularStarStatement.{u} E :=
  limitRowRegularStar_of_lowerBound E fun [NeZero _] =>
    nashSmallScaleLowerBound'_of_chartKernelNashLocalU hK nashSmoothSetChartDim'

end RicciFlow.Bamler.Structure
