/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.IntervalSelfsimilarAllDimensions
import RicciFlow.Bamler.Structure.IntervalAlmostSolitonIdentitiesPositiveTolerance
import RicciFlow.Bamler.Structure.AlmostSolitonIdentities
import RicciFlow.Bamler.Structure.IntervalWeightedComparisonAllDimensions

/-! Axiom check for the ported Bamler III Prop 7.1, 7.3 and 8.1 headlines. -/

open RicciFlow.Bamler.Structure

#print axioms isAlmostSelfsimilar_of_nash_drop_on_interval_all_dimensions
#print axioms IsAlmostSelfsimilar.pointedNashEntropy_oscillation_le_on_interval_all_dimensions
#print axioms IsAlmostSelfsimilar.almost_soliton_identities_on_interval_of_pos
#print axioms IsAlmostSelfsimilar.almost_soliton_identities
#print axioms weighted_kernel_measure_comparison_bound_on_interval_all_dimensions
#print axioms weighted_kernel_measure_comparison_bound_printed_entropy_on_interval_all_dimensions
