import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmClosed
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmNeighbourhoodSmooth
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleSublevelCover
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSubseqStarCoverUnifCSR

/-! # `Lem_tdrrm` proved, and the deep leaf `SubseqStarCoverUnif` over its remaining children

All children of `Lem_tdrrm` (Bamler III l.4777–4860) are now proved: Exists, Smooth, Unique,
RadiusModulus and NeighbourhoodSmooth. This file records `Lem_tdrrm` with no hypotheses, and
restates `SubseqStarCoverUnif` over the sublevel cover's room-pole child (Prop 15.26 at a shifted
pole) and Lane A's eight Cor 17.2 frontier children. -/

namespace RicciFlow.Bamler.Structure

/-- **`Lem_tdrrm`**, proved. -/
theorem noncollapsedRFLimitTdrrm : NoncollapsedRFLimitTdrrmStatement :=
  noncollapsedRFLimitTdrrm_of_neighbourhoodSmooth noncollapsedRFLimitTdrrmNeighbourhoodSmooth

/-- **`SubseqStarCoverUnif`** over the room-pole cover and Lane A's Cor 17.2 frontier. -/
theorem noncollapsedRFLimitSubseqStarCoverUnif_of_roomPole_frontier
    (hroom : NoncollapsedRFLimitRoomPoleCoverStatement)
    (hTransport : Prop171CanonicalTransportStatement.{0} 4)
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    NoncollapsedRFLimitSubseqStarCoverUnifStatement :=
  noncollapsedRFLimitSubseqStarCoverUnif_of_frontier noncollapsedRFLimitTdrrm
    (noncollapsedRFLimitSublevelCover_of_roomPole hroom) hTransport hBoot hFlatG hConeLimG hDegG
    hLim hCharts hOther

end RicciFlow.Bamler.Structure

#print axioms RicciFlow.Bamler.Structure.noncollapsedRFLimitTdrrm
#print axioms RicciFlow.Bamler.Structure.noncollapsedRFLimitSubseqStarCoverUnif_of_roomPole_frontier
