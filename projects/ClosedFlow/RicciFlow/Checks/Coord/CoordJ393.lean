import RicciFlow.Bamler.Structure.RowConjugateParabolicRescaleSplit

/-! Coordinator job J393 (2026-12-09): axioms of the split of (a2), the rescaled conjugate heat
flow of a row: (a2-i) reproduction, (a2-ii) variance, `IntegralMatch`, and the glue of (a2),
(R1) and Minkowski (F) over (a2-iii). -/

open RicciFlow.Bamler.Structure

#print axioms SmoothSeq.RowRescale.kernel_apply
#print axioms SmoothSeq.RowRescale.reproduction
#print axioms SmoothSeq.RowRescale.metricVariance_prob
#print axioms SmoothSeq.RowRescale.tendsto_metricVariance_prob
#print axioms SmoothSeq.RowRescale.integralMatch_conj
#print axioms rowConjugateParabolicRescale_of_supportIdent
#print axioms noncollapsedRFLimitRescaleExists_of_supportIdent
#print axioms noncollapsedSpacetimeStarCoverFinite_of_supportIdent
