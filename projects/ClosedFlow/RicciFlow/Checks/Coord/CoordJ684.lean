import RicciFlow.Bamler.Structure.Thm1569PoleNashSomeScaleProof

/-! Axiom check for job J684: (PN-a) `Thm1569PoleNashSomeScaleStatement` proved
(`thm1569PoleNashSomeScale`), hence (PN′) and (Gb-1a) unconditional. The route inputs at
`Δ = 1` (`canonicalSplittingRegularity_one`, `thm1528NullSliceAEOne`) and the pole
`ℛ ⊆ ℛ*(C')` (`thm1569PoleTopRegularStar`) are printed too: they carry no hypotheses. -/

universe u

open RicciFlow.Bamler.Structure

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Thm1569PoleNashSomeScaleStatement.{u} E :=
  thm1569PoleNashSomeScale E

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    WeakBckwdsDevSlabPoleNashConvergenceStatement.{u} E :=
  weakBckwdsDevSlabPoleNashConvergence_of_someScale (thm1569PoleNashSomeScale E)

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    WeakBckwdsDevSlabRowBracketL1Statement.{u} E :=
  weakBckwdsDevSlabRowBracketL1_of_slabPole
    (weakBckwdsDevSlabPoleNashConvergence_of_someScale (thm1569PoleNashSomeScale E))

#check @canonicalSplittingRegularity_one
#check @thm1528NullSliceAEOne
#check @thm1569PoleTopRegularStar
#print axioms canonicalSplittingRegularity_one
#print axioms thm1528NullSliceAEOne
#print axioms thm1569PoleTopRegularStar
#print axioms limitRowSlab_singularSlice_null_ae
#print axioms exists_mem_Ioo_neg_one_zero_of_conull
#print axioms thm1569PoleNashSomeScale
