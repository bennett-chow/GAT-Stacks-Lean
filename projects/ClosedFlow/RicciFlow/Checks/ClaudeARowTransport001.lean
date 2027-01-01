/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseRowTransportChildren

/-! Axiom audit (Claude A): child (c) of K1, `CentredBaseRowTransportStatement`, proved over
child (b) (`CentredBaseRowTransportChildren.lean`), and its generic children. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.centredBaseRowTransport
#print axioms RicciFlow.Bamler.Structure.RowTransport.mem_parabolicTimes_one_iff
#print axioms RicciFlow.Bamler.Structure.RowTransport.fDistanceWithin_restrictTime_congr
#print axioms RicciFlow.Bamler.Structure.RowTransport.aeIsometry_mapConjugateHeatFlow
#print axioms RicciFlow.Bamler.Structure.RowTransport.volume_times_diff_inter
#print axioms RicciFlow.Bamler.Structure.RowTransport.restrictRescaleAEIsometry
#print axioms RicciFlow.Bamler.Structure.RowTransport.convergesWithinOnCompacts_shift_transport
#print axioms RicciFlow.Bamler.Structure.RowTransport.shiftedPast
#print axioms RicciFlow.Bamler.Structure.RowTransport.shiftedPast_times
#print axioms RicciFlow.Bamler.Structure.RowTransport.shiftedPast_isHConcentrated
#print axioms RicciFlow.Bamler.Structure.RowTransport.shiftedPast_isFutureContinuous
#print axioms RicciFlow.Bamler.Structure.RowTransport.shiftedPast_flowIsometry
#print axioms RicciFlow.Bamler.Structure.RowTransport.shiftedPastAEIsometry
