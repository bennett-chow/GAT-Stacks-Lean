import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPerLimitNull
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowMass
/-! Axiom audit of the per-limit null restructure (Chat C): the cover of `𝒮*`, the global null
condition and box #8 from leaf children, none of which is `Box210NullEvery*`, a `StarCover` or
`SubseqSmoothSubset` statement. -/
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option pp.proofs true
open RicciFlow.Bamler.Structure

/-- **The loop-free composite.** Leaves: the uniform subsequence cover, the row Nash bound (for
the pole mass), row Nash identity, Theorem 15.45(a), the `ℛ*` floor and exponential moment, the
centre-ball Gaussian with `n`-dimensional charts, the chart dimension under the null condition,
and the singular cover (box #8 only). -/
theorem perLimit_composite
    (hcov : NoncollapsedRFLimitSubseqStarCoverUnifStatement)
    (hrn : NoncollapsedRFLimitRowNashStatement)
    (hrow : Box210RowNashStatement) (hlim : Box210IntrinsicConvergenceStatement)
    (hfloor : ∀ (n : ℕ) [NeZero n], LimitNashStarFloorStatement n)
    (hexp : ∀ (n : ℕ) [NeZero n], LimitNashStarExpMomentStatement n)
    (hball : ∀ (n : ℕ) [NeZero n], LimitNashCenterBallGaussianAtStatement n)
    (hdim : NoncollapsedRFLimitRegularDimensionAtStatement)
    (hsing : NoncollapsedRFLimitSingularCoverStatement) :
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
    bamStruct_thm_2_4b_of_children hmass hsing⟩

#check @perLimit_composite
#print axioms perLimit_composite
#print axioms noncollapsedRFLimitSubseqSmoothSubset_of_perLimit
#print axioms exists_nullAt_subseq
#print axioms limitNashSmallScaleRegularAt_of_children
#print axioms limitNashKernelFloorAt_of_children
#print axioms limitNashLocalGaussianAt_of_child
#print axioms noncollapsedRFLimitSubseqStarCover_of_unif
