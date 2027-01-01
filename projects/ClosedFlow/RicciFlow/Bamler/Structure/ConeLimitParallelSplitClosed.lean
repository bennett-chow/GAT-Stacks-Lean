import RicciFlow.Bamler.Structure.ConeLimitParallelRadial
import RicciFlow.Bamler.Structure.ConeLimitParallelTranslationFD
import RicciFlow.Bamler.Structure.ConeLimitParallelSplit

/-! # The local de Rham splitting in parallel coordinates, closed (cone engine)

`parallelCoordinatesLocalSplit_of_translation` takes the translation child; that child is
closed over the radial child in finite dimension (`parallelCoordinatesTranslation_of_radialChild`),
and the radial child is proved (`ParallelRadial.parallelRadialFlowTranslation`). This file
records both statements with no hypotheses. -/

universe u

namespace RicciFlow.Bamler.Structure

/-- **Parallel coordinates translate**, proved. -/
theorem parallelCoordinatesTranslation (k : ℕ) : ParallelCoordinatesTranslationStatement.{u} k :=
  parallelCoordinatesTranslation_of_radialChild (ParallelRadial.parallelRadialFlowTranslation k)

/-- **The local de Rham splitting in parallel coordinates**, proved. -/
theorem parallelCoordinatesLocalSplit (k : ℕ) : ParallelCoordinatesLocalSplitStatement.{u} k :=
  parallelCoordinatesLocalSplit_of_translation (parallelCoordinatesTranslation k)

end RicciFlow.Bamler.Structure
