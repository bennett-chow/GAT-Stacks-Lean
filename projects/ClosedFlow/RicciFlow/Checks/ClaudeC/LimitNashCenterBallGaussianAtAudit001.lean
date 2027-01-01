import RicciFlow.Bamler.Structure.LimitNashCenterBallGaussianAt
/-! Axiom audit of the centre-ball Gaussian integral for one limit (Chat C): proved over the
single posited blow-up child `LimitNashBlowupGaussianAtStatement n`, which enters as a
hypothesis; the Gaussian truncated-moment limit is proved outright. -/
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option pp.proofs true
open RicciFlow.Bamler.Structure

#check @limitNashCenterBallGaussianAt_of_child
#print LimitNashBlowupGaussianAtStatement
#print axioms limitNashCenterBallGaussianAt_of_child
#print axioms exists_gaussTruncMoment_ge
#print axioms integral_norm_sq_div_four_gaussianHeatMeasure
