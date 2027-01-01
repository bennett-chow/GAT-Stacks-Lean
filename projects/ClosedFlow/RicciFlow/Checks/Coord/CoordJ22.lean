import RicciFlow.Bamler.Structure.Box216BridgeTransport

/-! Axiom check for job J22 (`Box216BridgeTransport.lean`): ConeALE box #1 child (v), the bridge
transport `Box216BridgeTransportStatement`. -/

open RicciFlow.Bamler.Structure

example : Box216BridgeTransportStatement := box216BridgeTransport

#print axioms box216BridgeTransport
#print axioms Box216Transport.isOpen_preimage_of_eq_Iio
#print axioms Box216Transport.isLeftAccumulationTime_of_eq_Iio
#print axioms Box216Transport.isRegularPoint_restrict_iff_of_eq_Iio
#print axioms Box216Transport.times_eq_Iio
#print axioms Box216Transport.negTimes_eq_Iio
#print axioms Box216Transport.times_eq_negTimes
#print axioms Box216Transport.negTime
#print axioms Box216Transport.transportStatic
#print axioms Box216Transport.transportStatic_slice_apply
#print axioms Box216Transport.isRegularPoint_iff_neg
#print axioms Box216Transport.liftChart
#print axioms Box216Transport.chart_position_eq
