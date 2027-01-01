import RicciFlow.Bamler.Structure.ConeLimitParallelRadial

/-! Axiom audit (Chat C): `ParallelRadialFlowTranslationStatement k`, proved outright. -/

universe u

example (k : ℕ) : RicciFlow.Bamler.Structure.ParallelRadialFlowTranslationStatement.{u} k :=
  RicciFlow.Bamler.Structure.ParallelRadial.parallelRadialFlowTranslation k

#print axioms RicciFlow.Bamler.Structure.ParallelRadial.parallelRadialFlowTranslation
