/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChartProductSlice
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChartCoarea
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenLocalOsc
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenOscWeighted
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramFloorClosed
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFiberChart
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenJoint
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenJointMarkov
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenJointEnergy
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStartup
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFullPassingClosed
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStoppingTest
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedStop
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedStopEndpoint
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargeMass
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedRadiusCost
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedRadiusBox
import RicciFlow.Bamler.Structure.Prop173FloorReductionGenClosed

/-! # The joint route of the good-fiber selection in dimension `n`, assembled

Bamler III, arXiv:2009.03243v2, `Prop_Slicing_c` and `Lem_improve_rrm_10` (general `n`).

* `splitFiberSmallScaleOscillationWeightedGen`: the weighted small-scale oscillation, from the
  proved Gram floor, fiber chart, and chart coarea chain (product slice, local, cover).
* `splitFiberStoppingTestGen_of_domination`: the stopping test (1a) over the one open leaf
  `SplitChargedRadiusDominationStatementGen`; the charge mass, endpoint and box are proved.
* `splitFiberGoodSelectionGen_of_domination` and `selectedFiberFloorReductionGen_of_domination`:
  the good-fiber selection and the slicing / factor-ten layer over that same leaf.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Weighted small-scale oscillation in dimension `n`**, unconditionally. -/
theorem splitFiberSmallScaleOscillationWeightedGen (n : ℕ) :
    SplitFiberSmallScaleOscillationWeightedStatementGen.{u} E n :=
  splitFiberSmallScaleOscillationWeightedGen_of_children (splitFiberGramFloorGen n)
    (splitFiberLocalOscillationGen_of_children (splitFiberLocalChartGen n)
      (splitFiberChartEnergyGen_of_coarea (splitFiberChartCoareaGen_of_local
        (splitFiberChartCoareaLocalGen_of_productSlice splitFiberChartProductSliceGen))))

/-- **The stopping test (1a) in dimension `n`** over the charge-domination leaf. -/
theorem splitFiberStoppingTestGen_of_domination {n : ℕ}
    (hdom : SplitChargedRadiusDominationStatementGen.{u} E n) :
    SplitFiberStoppingTestStatementGen.{u} E n :=
  splitFiberStoppingTestGen_of_children splitStoppingChargeMassStatementGen_holds
    (splitStoppingChargedStopGen_of_children (splitChargedStopEndpointGen n)
      (splitChargedRadiusAtStopGen_of_domination_box hdom
        (splitChargedRadiusBoxStatementGen_holds n)))

/-- **The good-fiber selection in dimension `n`** over the charge-domination leaf. -/
theorem splitFiberGoodSelectionGen_of_domination {n : ℕ}
    (hdom : SplitChargedRadiusDominationStatementGen.{u} E n) :
    SplitFiberGoodSelectionStatementGen.{u} E n :=
  splitFiberGoodSelectionGen_of_joint_leaves (splitFiberStoppingTestGen_of_domination hdom)
    (splitFiberWeightedMarkovJointGen n) (splitFiberWeightedEnergyIntegralGen n)
    splitPassingStartupGen (splitFullPassingQuantGen n)
    (splitFiberSmallScaleOscillationWeightedGen n)

/-- **The slicing and factor-ten layer in dimension `n`** over the charge-domination leaf. -/
theorem selectedFiberFloorReductionGen_of_domination {n : ℕ}
    (hdom : SplitChargedRadiusDominationStatementGen.{u} E n) :
    SelectedFiberFloorReductionStatementGen.{u} E n :=
  selectedFiberFloorReductionGen_of_selection (splitFiberGoodSelectionGen_of_domination hdom)

end RicciFlow.Bamler.Structure
