import RicciFlow.Bamler.Structure.ConeLimitConeFlowTranslation

/-! Axiom audit (Claude C): the translations `Φ(·, 0, v)` of the radial translation flow are
isometric on `{q > 0}` (`ConeFlowTranslationIsometryStatement`), with no children. -/

open RicciFlow.Bamler.Structure in
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : ConeFlowTranslationIsometryStatement.{0} E k :=
  coneFlowTranslationIsometry

#print axioms RicciFlow.Bamler.Structure.coneFlowTranslationIsometry
#print axioms RicciFlow.Bamler.Structure.RadialTranslationFlow.exists_local_isometry
#print axioms RicciFlow.Bamler.Structure.RadialTranslationFlow.flow_split_eq
