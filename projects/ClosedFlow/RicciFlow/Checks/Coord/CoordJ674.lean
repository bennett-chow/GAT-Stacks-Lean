import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabBracketLeavesProof

/-! Axiom check for job J674: (1a-i) `WeakBckwdsRowBracketDefectStatement` proved; (Sc-2) over the
generic leaves (w3a), (w3b-loc), (n2a); (Gb-1a) over the primed slab pole convergence (PN′), which
is closed over (PN-a) `Thm1569PoleNashSomeScaleStatement`; (Gb-1) over (PN-a) and the generic
leaves. The `example`s check the theorems' types against the frozen nodes. -/

universe u

open RicciFlow.Bamler.Structure

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    WeakBckwdsRowBracketDefectStatement.{u} E :=
  weakBckwdsRowBracketDefect

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hPN : Thm1569PoleNashSomeScaleStatement.{u} E) :
    WeakBckwdsDevSlabRowBracketL1Statement.{u} E :=
  weakBckwdsDevSlabRowBracketL1_of_slabPole (weakBckwdsDevSlabPoleNashConvergence_of_someScale hPN)

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hw3a : RiemannianChartJacobianContinuousOnStatement.{0, u, u} E)
    (hw3b : RiemannianChartJacobianImageLocalStatement.{0, u, u} E)
    (hn2a : LaplacianLocalPullAtStatement.{0, 0, u, 0}) :
    Thm1569ScalarLimitPassageStatement.{u} E :=
  thm1569ScalarLimitPassage_of_genericLeaves E hw3a hw3b hn2a hn2a

#print axioms weakBckwdsRowBracketDefect
#print axioms thm1569ScalarLimitPassage_of_genericLeaves
#print axioms thm1569PoleNashSomeScale_of_poleNash
#print axioms WeakBckwdsRowHyps.limitRow_isAlmostSelfsimilar
#print axioms weakBckwdsDevSlabPoleNashConvergence_of_someScale
#print axioms weakBckwdsDevSlabRowBracketL1_of_slabPole
#print axioms weakBckwdsDevSlabPotentialBracket_of_nonCircularLeaves
