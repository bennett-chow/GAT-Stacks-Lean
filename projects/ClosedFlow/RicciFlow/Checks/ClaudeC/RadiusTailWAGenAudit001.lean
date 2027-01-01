import RicciFlow.Bamler.Structure.ConeLimitGenRadiusTailWAClosing

/-! Axiom audit of the dimension-`n` WA curvature-radius row tail and its Theorem 15.80
closing corollaries at `Δ = 3` (Claude C). -/

set_option autoImplicit false
open RicciFlow.Bamler.Structure

#print RowSliceRadiusTailWAStatementGen'
#check @rowSliceRadiusTailWAGen
#print axioms rowSliceRadiusTailWAGen
#check @rowSliceRadiusTailWAGen_of_two_le
#print axioms rowSliceRadiusTailWAGen_of_two_le
#check @slice_curvatureRadius_lt_eq_zero_of_finrank_le_one
#print axioms slice_curvatureRadius_lt_eq_zero_of_finrank_le_one
#check @rowSliceRadiusTailGen'_two_iff
#print axioms rowSliceRadiusTailGen'_two_iff
#check @rowSliceRadiusTailGen'_of_three_le
#print axioms rowSliceRadiusTailGen'_of_three_le
#check @rowMaximalStaticSliceGen_three_of_chartLeaves'
#print axioms rowMaximalStaticSliceGen_three_of_chartLeaves'
#check @splitConeLimitStatementGen'_three_of_chartLeaves'
#print axioms splitConeLimitStatementGen'_three_of_chartLeaves'
