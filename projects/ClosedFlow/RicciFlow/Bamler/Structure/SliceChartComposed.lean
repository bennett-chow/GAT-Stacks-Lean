/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartKernelPointwiseLower
import RicciFlow.Bamler.Structure.SliceChartGramPointKernelMass
import RicciFlow.Bamler.Structure.SliceChartGramPointAssembly
import RicciFlow.Bamler.Structure.SliceChartGramPointOscillation
import RicciFlow.Bamler.Structure.SliceChartGramTimeDerivative
import RicciFlow.Bamler.Structure.SliceChartInteriorDerivative

/-! # Composed slice-chart results

Bamler III, arXiv:2009.03243v2, Lemma `Lem_almost_eucl_slice_loc` (b). The local kernel
lower bound closes the kernel-mass child, and the Gram time derivative closes one input of
the Gram oscillation child. The Gram-point statement then rests only on the interior
estimate of Lemma 9.15(b) at orders two and three.
-/
set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
open Bamler.StdParabolic

/-- Conjugate kernel mass of small balls near the pole, unconditionally. -/
theorem sliceChartGramPointKernelMass : SliceChartGramPointKernelMassStatement.{u, uE} :=
  sliceChartGramPointKernelMass_of_pointwiseLower sliceChartGramPointKernelPointwiseLower

/-- Gram oscillation from the interior derivative window. -/
theorem sliceChartGramPointOscillation_of_window'
    (hW : SliceChartInteriorDerivativeWindowStatement.{u, uE}) :
    SliceChartGramPointOscillationStatement.{u, uE} :=
  sliceChartGramPointOscillation_of_window hW sliceChartGramTimeDerivative

/-- Pointwise Gram closeness from Lemma 9.15(b) at orders two and three. -/
theorem sliceChartGramPoint_of_interiorModel
    (h2 : StdParabolicInteriorModelAt.{u, uE} 2) (h3 : StdParabolicInteriorModelAt.{u, uE} 3) :
    SliceChartGramPointStatement.{u, uE} :=
  sliceChartGramPoint_of_children
    (sliceChartGramPointOscillation_of_window'
      (sliceChartInteriorDerivativeWindow_of_children h2 h3))
    sliceChartGramPointKernelMass

end RicciFlow.Bamler.Structure
