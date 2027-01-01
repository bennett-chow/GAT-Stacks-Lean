/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenSliceDimStar
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved

/-!
# The general-`n` regular slice dimension, closed

`RowSliceRegularSliceDimStatementGen'` over Lane B's proved `limitRowRegularStar` (`ℛ ⊆ ℛ*` on
limit-row windows, Bamler III `Cor_RRstar_RR`, used as an inclusion only). Lane B's
declaration-level census (side note `the project notes`) finds no
15.80 module in its closure and no Cor 17.2-frontier binder; its one internal `hnash` step is
discharged by the per-row small-scale Nash lower bound.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The general-`n` regular slice dimension**, with no hypotheses. -/
theorem rowSliceRegularSliceDimGen' {n k Δ : ℕ} :
    RowSliceRegularSliceDimStatementGen'.{u} E n k Δ :=
  rowSliceRegularSliceDimStatementGen'_of_regularStar (limitRowRegularStar (E := E))

end RicciFlow.Bamler.Structure
