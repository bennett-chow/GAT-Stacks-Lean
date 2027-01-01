import RicciFlow.Bamler.Structure.NashRowLimitCurvatureRadiusFloorProof

/-! Axiom check for job J224 (`NashRowLimitCurvatureRadiusFloorProof.lean`). -/

open RicciFlow.Bamler.Structure

#print axioms mem_regularPart_and_time_le_of_mem_regularParabolicBall
#print axioms parabolicBall_mono_radius_of_nonneg
#print axioms RegularUnscathed.mono_radius
#print axioms RegularCurvatureBound.mono_radius
#print axioms nashRowLimitCurvatureSubseqStar'_of_transferCore
#print axioms nashRowStarRadiusCapture'_of_children
#print axioms nashRowLimitCurvatureRadiusFloor'_of_transferCore
#print axioms nashRowLimitCurvatureRadiusFloor'_of_radiusChildren
