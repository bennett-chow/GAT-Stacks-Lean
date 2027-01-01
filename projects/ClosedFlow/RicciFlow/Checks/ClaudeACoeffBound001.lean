import RicciFlow.Bamler.Structure.CentredChartCoordCoeffBoundJetProof

/-! Axiom audit (Claude Lane A): child (a2-iii-3), eventual `C^r` bounds of the chart
coefficients (`CentredChartCoordCoeffBoundStatement`), over its three children and closed. -/

open RicciFlow.Bamler.Structure in
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    CentredChartCoordCoeffBoundStatement.{0} E :=
  centredChartCoordCoeffBound_of_children centredChartCoordInputJetBound
    centredChartCoordMetricCompact centredChartCoordCoeffAlgebra

#print axioms RicciFlow.Bamler.Structure.centredChartCoordCoeffBound
#print axioms RicciFlow.Bamler.Structure.centredChartCoordCoeffBound_of_children
#print axioms RicciFlow.Bamler.Structure.centredChartCoordCoeffAlgebra
#print axioms RicciFlow.Bamler.Structure.centredChartCoordInputJetBound
#print axioms RicciFlow.Bamler.Structure.centredChartCoordMetricCompact
#print axioms RicciFlow.Bamler.Structure.ccb_comp_bound
#print axioms RicciFlow.Bamler.Structure.ccb_slice_eventually_bound
#print axioms RicciFlow.Bamler.Structure.ccb_norm_iteratedFDeriv_pi_le
#print axioms RicciFlow.Bamler.Structure.ccb_norm_iteratedFDeriv_fderiv_apply_le
#print axioms RicciFlow.Bamler.Structure.ccb_rowMetric_contDiffAt
#print axioms RicciFlow.Bamler.Structure.ccb_rowTime_contDiffAt
#print axioms RicciFlow.Bamler.Structure.ccb_read_setup
#print axioms RicciFlow.Bamler.Structure.ccb_mem_region
#print axioms RicciFlow.Bamler.Structure.ccb_chartGram_det_ne_zero
#print axioms RicciFlow.Bamler.Structure.ccb_isOpen_lrstChartRegion
#print axioms RicciFlow.Bamler.Structure.ccb_contDiffAt_GA
#print axioms RicciFlow.Bamler.Structure.ccb_contDiffAt_GB
#print axioms RicciFlow.Bamler.Structure.ccb_contDiffAt_coord
#print axioms RicciFlow.Bamler.Structure.ccb_nat_le_infty
