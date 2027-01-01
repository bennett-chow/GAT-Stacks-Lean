/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatThirdEvolutionProof
import RicciFlow.Bamler.MetricFlow.HeatHessianEvolutionAssembly
import RicciFlow.Bamler.MetricFlow.HeatHessianJointSmooth
import RicciFlow.Bamler.Structure.SliceChartTopComposed

/-! # Lemma 9.15(b) at order three and the selected-fiber slice charts, unconditionally

Bamler III, arXiv:2009.03243v2, Lemma 9.15(b) and Lemma `Lem_almost_eucl_slice_loc`.

The tensor evolution of `∇³u` under Ricci flow (`thirdTensorEvolution`) gives the order-three
child `ThirdOrderHeatStatement`, hence the interior estimate `StdParabolicInteriorModelAt 3`; with
the order-two estimate `stdParabolicInteriorModelAt_two` this closes
`SelectedFiberSliceChartStatement`.
-/

set_option autoImplicit false
universe u uE

namespace RicciFlow.Bamler.Structure

open Bamler.StdParabolic

/-- **The order-three child of Lemma 9.15(b)**: joint smoothness and the evolution inequality of
`|∇³u|²` under Ricci flow. -/
theorem thirdOrderHeat : ThirdOrderHeatStatement.{u, uE} :=
  thirdOrderHeat_of_tensorEvolution thirdTensorEvolution

/-- **The interior Lemma 9.15(b) at order three.** -/
theorem stdParabolicInteriorModelAt_three : StdParabolicInteriorModelAt.{u, uE} 3 :=
  stdParabolicInteriorModelAt_three_of_identity hessianJointSmooth hessianEvolutionIdentity
    thirdOrderHeat

/-- **The selected-fiber slice charts** (Lemma `Lem_almost_eucl_slice_loc`). -/
theorem selectedFiberSliceChart : SelectedFiberSliceChartStatement.{u, uE} :=
  selectedFiberSliceChartStatement_of_interiorModel stdParabolicInteriorModelAt_two
    stdParabolicInteriorModelAt_three

end RicciFlow.Bamler.Structure
