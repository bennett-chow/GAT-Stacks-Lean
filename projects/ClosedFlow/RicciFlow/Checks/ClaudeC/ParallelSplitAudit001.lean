import RicciFlow.Bamler.Structure.ConeLimitParallelSplit

/-! Axiom audit (Chat C): the local de Rham splitting over the translation child alone. -/

universe u

open RicciFlow.Bamler.Structure in
example (k : ℕ) (htrans : ParallelCoordinatesTranslationStatement.{u} k) :
    ParallelCoordinatesLocalSplitStatement.{u} k :=
  parallelCoordinatesLocalSplit_of_translation htrans

open RicciFlow.Bamler.Structure in
example (k : ℕ) : ParallelCoordinatesLevelChartStatement.{u} k :=
  parallelCoordinatesLevelChart k

#print axioms RicciFlow.Bamler.Structure.parallelCoordinatesLocalSplit_of_translation
#print axioms RicciFlow.Bamler.Structure.parallelCoordinatesLocalSplit_of_children
#print axioms RicciFlow.Bamler.Structure.parallelCoordinatesLevelChart
#print axioms RicciFlow.Bamler.Structure.exists_level_immersion
#print axioms RicciFlow.Bamler.Structure.card_le_four_of_orthonormal
