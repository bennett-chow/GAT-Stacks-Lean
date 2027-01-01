import RicciFlow.Bamler.Structure.BoxThm25PerLimit
/-! Axiom audit of box #6 (`bamStruct_thm_2_5`) over the per-limit leaves (Chat C): the leaves
of `perLimit_composite` without the singular cover; no unprimed small-scale Nash statement. -/
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option pp.proofs true
open RicciFlow.Bamler.Structure

#print BamStructBoxes.bamStruct_thm_2_5_Statement
#check @regularPart_isSmoothAt_of_perLimit
#print axioms regularPart_isSmoothAt_of_perLimit
#check @bamStruct_thm_2_5_of_perLimit
#print axioms bamStruct_thm_2_5_of_perLimit

/-- Box #6 from exactly the leaf list. -/
example
    (hcov : NoncollapsedRFLimitSubseqStarCoverUnifStatement)
    (hrn : NoncollapsedRFLimitRowNashStatement)
    (hrow : Box210RowNashStatement) (hlim : Box210IntrinsicConvergenceStatement)
    (hfloor : ∀ (n : ℕ) [NeZero n], LimitNashStarFloorStatement n)
    (hexp : ∀ (n : ℕ) [NeZero n], LimitNashStarExpMomentStatement n)
    (hball : ∀ (n : ℕ) [NeZero n], LimitNashCenterBallGaussianAtStatement n)
    (hdim : NoncollapsedRFLimitRegularDimensionAtStatement) :
    BamStructBoxes.bamStruct_thm_2_5_Statement :=
  bamStruct_thm_2_5_of_perLimit hcov hrn hrow hlim hfloor hexp hball hdim
