/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingGramTopReserve
import RicciFlow.Bamler.Structure.OneCoordinateWedgeContinuation
import RicciFlow.Bamler.Structure.OneCoordinateBandCalibration
import RicciFlow.Bamler.Structure.StrongSplittingRelativeEnergy
import RicciFlow.Bamler.Structure.OriginalStoppingGramImprovement

/-! PaperLean type and axiom check for Chat A's Gram continuation leaves (commit 22c16e34f). -/

open RicciFlow.Bamler.Structure RicciFlow.Geometry.Operator

#check @exists_strict_normalizedSplittingGram_on_upper_range
#check @one_coordinate_gram_error_le_actual_wedge_evolution
#check @one_coordinate_calibrated_subband_gram_error_le
#check @integral_normGradSq_matrix_combination_le
#check @splittingLinearAction_mul
#check @IsStrongSplittingMap.relative_matrix_slice_energy_lt
#print axioms exists_strict_normalizedSplittingGram_on_upper_range
#print axioms one_coordinate_gram_error_le_actual_wedge_evolution
#print axioms one_coordinate_calibrated_subband_gram_error_le
#print axioms integral_normGradSq_matrix_combination_le
#print axioms splittingLinearAction_mul
#print axioms IsStrongSplittingMap.relative_matrix_slice_energy_lt
#print OriginalStoppingPairEndpointStatement
#print OriginalStoppingGramImprovementStatement
