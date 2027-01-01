/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxParallelRadial
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxParallelTranslationFD
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxParallelSplit

/-! # The local de Rham splitting in parallel coordinates, closed (cone engine)

Dimension-`n` port of `ConeLimitParallelSplitClosed` (Lane C).
`parallelCoordinatesLocalSplit_of_translationGen` takes the translation child; that child is
closed over the radial child in finite dimension
(`parallelCoordinatesTranslation_of_radialChildGen`), and the radial child is proved
(`ParallelRadialGen.parallelRadialFlowTranslation`). This file records both statements with
no hypotheses. -/

set_option autoImplicit false
universe u

namespace RicciFlow.Bamler.Structure

/-- **Parallel coordinates translate**, proved. -/
theorem parallelCoordinatesTranslationGen (n k : ℕ) :
    ParallelCoordinatesTranslationStatementGen'.{u} n k :=
  parallelCoordinatesTranslation_of_radialChildGen
    (ParallelRadialGen.parallelRadialFlowTranslation n k)

/-- **The local de Rham splitting in parallel coordinates**, proved. -/
theorem parallelCoordinatesLocalSplitGen (n k : ℕ) :
    ParallelCoordinatesLocalSplitStatementGen'.{u} n k :=
  parallelCoordinatesLocalSplit_of_translationGen (parallelCoordinatesTranslationGen n k)

end RicciFlow.Bamler.Structure
