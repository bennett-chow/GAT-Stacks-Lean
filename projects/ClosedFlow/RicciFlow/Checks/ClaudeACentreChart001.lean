/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreChartProof

/-! Statement-freeze audit (Claude A): the two children of `CentredLimitCentreChartStatement`
(`CentredLimitCentreChartProof.lean`), the proved generic steps and the assembly. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @CentredLimitCentreChartStatement
#check @CentredLimitCentreUnscathedStatement
#check @CentredLimitCentreDimStatement
#print axioms centreWindow_nontrivial
#print axioms restrict_regularCharts_compatible
#print axioms exists_regularChart_of_isUnscathed_restrict
#print axioms centredLimitPointsConverge_time
#print axioms centredLimitCentreChart_of_children
