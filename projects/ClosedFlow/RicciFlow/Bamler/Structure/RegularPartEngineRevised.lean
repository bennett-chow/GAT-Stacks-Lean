/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartEngine
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingRevised

/-! # The revised regular-chart slice convergence over the engine

`RegularChartSliceConvergenceStatement'` guards the dimension clause by `Nonempty c.Carrier`.
It is exactly the bad-row form of the per-slice engine, so it follows from
`LimitRowSliceEngineStatement` alone, without the empty-chart child.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`RegularChartSliceConvergenceStatement'` over the per-slice engine.** -/
theorem regularChartSliceConvergence'_of_engine {n : ℕ}
    (hG : LimitRowSliceEngineStatement.{u} E) :
    RegularChartSliceConvergenceStatement'.{u} E n := by
  intro hne hdim Y X hlim φ R C hlimit c s hs hs0
  exact regularPartSliceEngine_of_limitRow hG hdim Y X hlim φ R C hlimit c s hs hs0

end RicciFlow.Bamler.Structure
