/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingGramChart
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartVolume

/-! # The Gram child of `Thm_limit_from_strong_splitting`, discharged

Bamler III, arXiv:2009.03243v2, `Thm_limit_from_strong_splitting` (TeX line 5331): both
children of `strongSplittingSliceGram_of_children` are proved
(`sliceGramChartConvergence`, `sliceChartVolumeLower`). Composition only.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Gram identity of the limit coordinates, proved.** -/
theorem strongSplittingSliceGram (k : ℕ) : StrongSplittingSliceGramStatement.{u} E k :=
  strongSplittingSliceGram_of_children (sliceGramChartConvergence k) sliceChartVolumeLower

end RicciFlow.Bamler.Structure
