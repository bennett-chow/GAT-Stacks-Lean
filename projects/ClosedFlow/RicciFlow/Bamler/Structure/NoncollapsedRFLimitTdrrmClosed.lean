import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmExtension
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmSmooth
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmRadiusModulus
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmNeighbourhood

/-! # `Lem_tdrrm` over its two remaining chart estimates

`noncollapsedRFLimitTdrrm_of_children` takes the Exists, Smooth, Unique and Extension children.
Exists, Smooth and Unique are proved outright; Extension is closed over Smooth and two chart
estimates (`NoncollapsedRFLimitTdrrmRadiusModulusStatement`,
`NoncollapsedRFLimitTdrrmNeighbourhoodStatement`, Bamler III l.4836–4859). This file assembles
`Lem_tdrrm` over those two estimates alone. -/

namespace RicciFlow.Bamler.Structure

/-- **`Lem_tdrrm`** over the radius-modulus and neighbourhood chart estimates. -/
theorem noncollapsedRFLimitTdrrm_of_estimates
    (hmod : NoncollapsedRFLimitTdrrmRadiusModulusStatement)
    (hnb : NoncollapsedRFLimitTdrrmNeighbourhoodStatement) :
    NoncollapsedRFLimitTdrrmStatement :=
  noncollapsedRFLimitTdrrm_of_children noncollapsedRFLimitTdrrmExists
    noncollapsedRFLimitTdrrmSmooth noncollapsedRFLimitTdrrmUnique
    (noncollapsedRFLimitTdrrmExtension_of_children noncollapsedRFLimitTdrrmSmooth hmod hnb)

/-- **`Lem_tdrrm`** over the single remaining child `NeighbourhoodSmooth` (Bamler II Thm 9.58 on
the rows); the radius modulus is `noncollapsedRFLimitTdrrmRadiusModulus`. -/
theorem noncollapsedRFLimitTdrrm_of_neighbourhoodSmooth
    (hch : NoncollapsedRFLimitTdrrmNeighbourhoodSmoothStatement) :
    NoncollapsedRFLimitTdrrmStatement :=
  noncollapsedRFLimitTdrrm_of_estimates noncollapsedRFLimitTdrrmRadiusModulus
    (noncollapsedRFLimitTdrrmNeighbourhood_of_child hch)

end RicciFlow.Bamler.Structure

#print axioms RicciFlow.Bamler.Structure.noncollapsedRFLimitTdrrm_of_estimates
#print axioms RicciFlow.Bamler.Structure.noncollapsedRFLimitTdrrm_of_neighbourhoodSmooth
