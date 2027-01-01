/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartComposed
import RicciFlow.Bamler.Structure.SliceChartNormalOscillation
import RicciFlow.Bamler.Structure.SliceChartUniformChartRiemannian
import RicciFlow.Bamler.Structure.SliceChartUniformChart
import RicciFlow.Bamler.Structure.SliceChartOscillation
import RicciFlow.Bamler.Structure.SliceChartC1Approximation
import RicciFlow.Bamler.Structure.SelectedFiberSliceChart

/-! # The selected-fiber slice charts from Lemma 9.15(b)

Bamler III, arXiv:2009.03243v2, Lemma `Lem_almost_eucl_slice_loc`. The uniform charts are now
unconditional (normal-coordinate oscillation via Jacobi fields), so the whole slice-chart chain,
down to `SelectedFiberSliceChartStatement`, rests only on the interior estimate of Lemma 9.15(b)
at orders two and three (`StdParabolicInteriorModelAt 2` and `3`).
-/
set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
open Bamler.StdParabolic

/-- Uniform `(1 ± θ)` charts near the pole, unconditionally. -/
theorem sliceChartUniformChart : SliceChartUniformChartStatement.{u, uE} :=
  sliceChartUniformChart_of_children
    (sliceChartUniformChartRiemannian_of_oscillation sliceChartNormalOscillation)

/-- Chart derivative oscillation from Lemma 9.15(b) at order two. -/
theorem sliceChartOscillation_of_interiorModel (h2 : StdParabolicInteriorModelAt.{u, uE} 2) :
    SliceChartOscillationStatement.{u, uE} :=
  sliceChartOscillation_of_children (sliceChartInteriorDerivative_of_children h2)
    sliceChartUniformChart

/-- The selected-fiber slice charts from Lemma 9.15(b) at orders two and three. -/
theorem selectedFiberSliceChartStatement_of_interiorModel
    (h2 : StdParabolicInteriorModelAt.{u, uE} 2) (h3 : StdParabolicInteriorModelAt.{u, uE} 3) :
    SelectedFiberSliceChartStatement.{u, uE} :=
  selectedFiberSliceChartStatement_of_c1Approximation
    (sliceChartC1Approximation_of_children (sliceChartGramPoint_of_interiorModel h2 h3)
      (sliceChartOscillation_of_interiorModel h2))

end RicciFlow.Bamler.Structure
