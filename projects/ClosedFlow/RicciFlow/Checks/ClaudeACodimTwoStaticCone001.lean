/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoStaticCone

/-! PaperLean type and axiom check for the codimension-two cone contradiction
over its three children. -/

open RicciFlow.Bamler.Structure

#check @codimTwoStaticConeContradiction_of_children
#print axioms codimTwoStaticConeContradiction_of_children
#print axioms CodimTwoConeSlice.card_link_eq_one
#print axioms card_eq_one_of_card_eq_two_mul_exp
