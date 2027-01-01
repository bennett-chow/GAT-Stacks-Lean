import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSingularCover
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowMass
/-! Axiom audit (Chat C): the singular cover of box #8 from the uniform subsequence cover of
`𝒮*(κ)`, and box #8 (`bamStruct_thm_2_4b`) from the per-limit leaves without
`NoncollapsedRFLimitSingularCoverStatement`. -/
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option pp.proofs true
open RicciFlow.Bamler.Structure

#print BamStructBoxes.bamStruct_thm_2_4b_Statement
#check @singularSliceCoverAt_of_setSliceCoverAt
#print axioms singularSliceCoverAt_of_setSliceCoverAt
#check @noncollapsedRFLimitSingularCover_of_subseqStarCoverUnif
#print axioms noncollapsedRFLimitSingularCover_of_subseqStarCoverUnif

/-- Box #8 from the uniform subsequence cover and the row Nash bound (pole mass) only. -/
example
    (hcov : NoncollapsedRFLimitSubseqStarCoverUnifStatement)
    (hrn : NoncollapsedRFLimitRowNashStatement) :
    BamStructBoxes.bamStruct_thm_2_4b_Statement :=
  bamStruct_thm_2_4b_of_children (noncollapsedRFLimitPoleMass_of_nash hrn)
    (noncollapsedRFLimitSingularCover_of_subseqStarCoverUnif hcov)

/-- The three conclusions of `perLimit_composite` from its leaves WITHOUT the singular cover. -/
example
    (hcov : NoncollapsedRFLimitSubseqStarCoverUnifStatement)
    (hrn : NoncollapsedRFLimitRowNashStatement)
    (hrow : Box210RowNashStatement) (hlim : Box210IntrinsicConvergenceStatement)
    (hfloor : ∀ (n : ℕ) [NeZero n], LimitNashStarFloorStatement n)
    (hexp : ∀ (n : ℕ) [NeZero n], LimitNashStarExpMomentStatement n)
    (hball : ∀ (n : ℕ) [NeZero n], LimitNashCenterBallGaussianAtStatement n)
    (hdim : NoncollapsedRFLimitRegularDimensionAtStatement) :
    NoncollapsedRFLimitStarCoverStatement ∧ Box210NullEveryStatement ∧
      BamStructBoxes.bamStruct_thm_2_4b_Statement := by
  have hmass : NoncollapsedRFLimitPoleMassStatement := noncollapsedRFLimitPoleMass_of_nash hrn
  have hsmall : ∀ (n : ℕ) [NeZero n], LimitNashSmallScaleRegularAtStatement n := fun n _ =>
    limitNashSmallScaleRegularAt_of_children
      (limitNashKernelFloorAt_of_children (n := n) box210Setting (hfloor n) (hexp n))
      (limitNashLocalGaussianAt_of_child (hball n)) hdim
  have hsub : NoncollapsedRFLimitSubseqSmoothSubsetStatement :=
    noncollapsedRFLimitSubseqSmoothSubset_of_perLimit hcov hmass hrow hlim hsmall
  have hstar : NoncollapsedRFLimitStarCoverStatement := noncollapsedRFLimitStarCover_of_children
    (noncollapsedRFLimitSubseqStarCover_of_unif hcov) hsub
  exact ⟨hstar, box210NullEvery_of_children hmass hstar,
    bamStruct_thm_2_4b_of_children hmass
      (noncollapsedRFLimitSingularCover_of_subseqStarCoverUnif hcov)⟩
