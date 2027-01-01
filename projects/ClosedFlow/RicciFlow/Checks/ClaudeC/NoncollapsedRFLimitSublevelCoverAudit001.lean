import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSublevelCover

/-! Axiom audit of the §2.3 sublevel cover (`Prop_cover_sublevel_tdrrm`) over its pole-centred
child, and of the generic slice-exhaustion core (Claude C). -/

open RicciFlow.Bamler.Structure

#print Bamler.MetricFlow.PoleSublevelCover
#check @Bamler.MetricFlow.sublevelSliceCover_of_poleCover
#print axioms Bamler.MetricFlow.sublevelSliceCover_of_poleCover
#print NoncollapsedRFLimitPoleSublevelCoverStatement
#check @noncollapsedRFLimitSublevelCover_of_pole
#print axioms noncollapsedRFLimitSublevelCover_of_pole
