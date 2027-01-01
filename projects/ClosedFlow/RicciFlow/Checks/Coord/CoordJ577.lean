import RicciFlow.Bamler.Structure.Thm1569ScalarProof

/-! Axiom check for job J577: Theorem 15.69 hS `Thm1569ScalarStatement`, split into
(Sc-1) row slice defects and (Sc-2) the limit passage; (Sc-1) closed over the existing pole Nash
convergence child and (Sc-1a). The `example` checks the glue's type against the frozen node. -/

universe u

open RicciFlow.Bamler.Structure

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hpole : Thm1569PoleNashConvergenceStatement.{u} E)
    (hWent : Thm1569RowWEntropyOfNashStatement.{u} E)
    (hpass : Thm1569ScalarLimitPassageStatement.{u} E) :
    Thm1569ScalarStatement.{u} E :=
  thm1569Scalar_of_leaves hpole hWent hpass

#print axioms thm1569_eventually_slab
#print axioms thm1569_rowNash_nonpos
#print axioms thm1569RowScalarL1_of_children
#print axioms thm1569Scalar_of_children
#print axioms thm1569Scalar_of_leaves
