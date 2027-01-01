import RicciFlow.Bamler.Structure.WeakBckwdsDevLimitCoreBaseMomentProof

/-! Axiom check for job J679: (KC-b) `WeakBckwdsDevLimitCoreBaseMomentStatement` over the child
(KC-b-m) `WeakBckwdsDevLimitCoreNeighbourhoodMassStatement`, with the generic Markov lemma
`integral_infDist_le_of_neighbourhood_mass`. The `example` checks the glue's type against the
frozen node. -/

universe u

open RicciFlow.Bamler.Structure

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hm : WeakBckwdsDevLimitCoreNeighbourhoodMassStatement.{u} E) :
    WeakBckwdsDevLimitCoreBaseMomentStatement.{u} E :=
  weakBckwdsDevLimitCoreBaseMoment_of_children hm

#print axioms weakBckwdsDevLimitCore_eq_empty_of_neg
#print axioms integral_infDist_le_of_neighbourhood_mass
#print axioms weakBckwdsDevLimitCoreBaseMoment_of_children
