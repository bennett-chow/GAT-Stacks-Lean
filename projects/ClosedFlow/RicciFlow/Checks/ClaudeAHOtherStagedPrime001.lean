/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitEngineConeGen
import RicciFlow.Bamler.Structure.Prop171OtherDimensionsStagedPrime
import RicciFlow.Bamler.Structure.Prop173StatementGen

/-! # Check: the dimension-`n` cone engine, Prop 17.3 and the primed staged `hOther`

Statements and axiom closure of the declarations of `ConeLimitEngineConeGen`,
`Prop173StatementGen` and `Prop171OtherDimensionsStagedPrime`.
-/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @SplitStaticLimitGen
#check @SplitConeLimitGen
#check @SplitConeLimitStatementGen
#check @Prop173StatementGen
#check @UnitSplitStaticSelfsimilarRadiusBoundGen
#check @Prop171OtherDimensionsStagedStatement'
#check @heatNormalizationGen_four
#check @splitConeDensityGen_four
#check @splitConeLimitStatementGen_four_iff
#check @splitConeLimitStatement_of_gen_four
#check @ClosedUnitRicciSource.kSplit_two
#check @unitSplitStaticSelfsimilarRadiusBoundGen_two_iff
#check @prop173StatementGen_four_iff
#check @prop171OtherDimensions_of_staged'
#check @prop171OtherDimensionsStaged_of_prime

#print axioms heatNormalizationGen_four
#print axioms splitConeDensityGen_four
#print axioms SplitStaticLimitGen.toFour
#print axioms SplitStaticLimit.toGen
#print axioms SplitConeLimitGen.toFour
#print axioms SplitConeLimit.toGen
#print axioms splitConeLimitStatementGen_four_iff
#print axioms splitConeLimitStatement_of_gen_four
#print axioms ClosedUnitRicciSource.kSplit_two
#print axioms unitSplitStaticSelfsimilarRadiusBoundGen_two_iff
#print axioms prop173StatementGen_four_iff
#print axioms prop171OtherDimensions_of_staged'
#print axioms prop171OtherDimensionsStaged_of_prime
