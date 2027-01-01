import RicciFlow.Bamler.Structure.LimitNashStarFloor
/-! Axiom audit of `limitNashStarFloor` (Chat C): the floor `f_x ≥ -C` on `ℛ*_s` at small scales
(Bamler III, `eq_fxpinfty_bounds`, first half), the leaf `LimitNashStarFloorStatement n` of box #6.
-/
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option pp.proofs true
open RicciFlow.Bamler.Structure

#print LimitNashStarFloorStatement
#check @limitNashStarFloor
#print axioms limitNashStarFloor
#check @rowNashBase_uniform
#print axioms rowNashBase_uniform
#check @neg_le_nashIntegrand_of_rows
#print axioms neg_le_nashIntegrand_of_rows

/-- The leaf at every dimension, in the form consumed by `bamStruct_thm_2_5_of_perLimit`. -/
example : ∀ (n : ℕ) [NeZero n], LimitNashStarFloorStatement n :=
  fun n _ => limitNashStarFloor n
