/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.IntervalImprovedL2AllDimensions
import RicciFlow.Bamler.Structure.ImprovedL2
import RicciFlow.Bamler.Structure.StrongSplittingProperties
import RicciFlow.Bamler.Structure.StrongSplittingGramLp
import RicciFlow.Bamler.Structure.AlmostRadialConstruction

/-! PaperLean axiom check for the ported Bamler III Propositions 6.2, 12.21 and 13.1. -/

open RicciFlow.Bamler.Structure

-- Proposition 6.2
#print axioms improved_weighted_L2_estimates_on_interval_all_dimensions
#print axioms improved_weighted_L2_estimates
-- Proposition 12.21
#print axioms IsStrongSplittingMap.quantitative_properties
#print axioms IsStrongSplittingMap.gram_rpow_integral_le_on_epsilon_band
-- Proposition 13.1
#print axioms IsStrongSplittingMap.almostRadial_homogeneous_estimates
