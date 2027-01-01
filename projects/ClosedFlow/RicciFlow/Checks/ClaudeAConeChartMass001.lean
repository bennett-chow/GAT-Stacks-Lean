/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeChartMass

/-! PaperLean type and axiom check for the Gaussian mass of the cone chart images. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @codimTwoConeChartMassGen
#print axioms codimTwoConeChartMassGen
#print axioms exists_coneHalfModel_equiv
#print axioms CodimTwoBadRowGen.sliceMeasure_iUnion_image_eq
#print axioms CodimTwoBadRowGen.kernel_eq_mul_exp
