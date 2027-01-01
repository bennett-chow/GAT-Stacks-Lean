import RicciFlow.Bamler.Structure.Cor172Chain

/-! # The deep leaf `SubseqStarCoverUnif` with the working assumption from Lane A's Cor 17.2

`noncollapsedRFLimitSubseqStarCoverUnif_of_children` takes `CanonicalSplittingRegularityFour`
as a child. Lane A's `canonicalSplittingRegularityFour_frontier` (`Cor172Chain.lean`) proves it
over the Prop 16.1 / 17.1 / 17.3 frontier children; this file consumes that theorem, so the
leaf rests on Lem_tdrrm, the sublevel cover and A's frontier children. -/

namespace RicciFlow.Bamler.Structure

/-- **`SubseqStarCoverUnif` over Lem_tdrrm, the sublevel cover and A's Cor 17.2 frontier.** -/
theorem noncollapsedRFLimitSubseqStarCoverUnif_of_frontier
    (htd : NoncollapsedRFLimitTdrrmStatement)
    (hcov : NoncollapsedRFLimitSublevelCoverStatement)
    (hTransport : Prop171CanonicalTransportStatement.{0} 4)
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    NoncollapsedRFLimitSubseqStarCoverUnifStatement :=
  noncollapsedRFLimitSubseqStarCoverUnif_of_children htd
    (canonicalSplittingRegularityFour_frontier hTransport hBoot hFlatG hConeLimG hDegG hLim
      hCharts hOther) hcov

end RicciFlow.Bamler.Structure

#print axioms RicciFlow.Bamler.Structure.noncollapsedRFLimitSubseqStarCoverUnif_of_frontier
