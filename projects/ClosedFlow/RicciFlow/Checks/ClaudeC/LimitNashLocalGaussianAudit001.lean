import RicciFlow.Bamler.Structure.LimitNashLocalGaussian

/-! Axiom audit of the local Gaussian statement at a regular limit point over its centre-ball
child (Claude C). -/

open RicciFlow.Bamler.Structure

#print LimitNashLocalGaussianStatement
#print LimitNashCenterBallGaussianStatement
#check @limitNashLocalGaussian_of_child
#check @nashMeasure_real_compl_ball_le
#check @ball_subset_regularSlice_of_isHCenter
#print axioms limitNashLocalGaussian_of_child
#print axioms nashMeasure_real_compl_ball_le
#print axioms wassersteinOnePrimal_dirac_kernel_le_of_isHCenter
#print axioms ball_subset_regularSlice_of_isHCenter
