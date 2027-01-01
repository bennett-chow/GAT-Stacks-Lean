/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingHessianSmallDim
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartFormula
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingGramProof
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCompactness
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCoordinateBound
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartMetricChildren
import RicciFlow.Analysis.Heat.ParabolicInteriorChartBoundProof
import RicciFlow.Analysis.Heat.ParabolicInteriorChartChildren
import RicciFlow.Analysis.Heat.HeatHessianSubsolution
import RicciFlow.Bamler.MetricFlow.HeatHessianEvolutionAssembly

/-! # `Thm_limit_from_strong_splitting` (slice identities) at the current frontier

Bamler III, arXiv:2009.03243v2, Theorem 15.50 (`Thm_limit_from_strong_splitting`, TeX line
5331), in the slice form `LimitFromStrongSplittingStatement E k`. Composition only.

* The Hessian subsolution inequality is unconditional, from Lane B's `hessianEvolution`
  (`HeatHessianEvolutionAssembly.lean`): `heatHessianSubsolution`.
* For `2 ≤ dim`, the Hessian and time children follow from it, the chart formulas and the
  proved local mean value inequality (`sliceRowHessianSmall_of_subsolution_of_two_le`).
* The Gram child is `strongSplittingSliceGram`.
* The compactness child goes through the coordinate bound, the shared parabolic core (over
  the Euclidean interior estimate, `sliceChartLaplacianFormula` and `chartVolumeLower`) and
  the chart metric family bound (over Hamilton's coordinate-tensor lemma).

The remaining inputs are `EuclideanParabolicInteriorStatement d` and
`HamiltonChartMetricTensorStatement E`.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

open RicciFlow.Analysis.Heat RicciFlow.Analysis.Heat.ParabolicInterior

/-- **The Hessian subsolution inequality, unconditionally** (`C = 4`). -/
theorem heatHessianSubsolution : HeatHessianSubsolutionStatement.{u, uE} :=
  heatHessianSubsolution_of_evolution Bamler.StdParabolic.hessianEvolution

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Single-time Hessian smallness in dimension `≥ 2`, unconditionally.** -/
theorem sliceRowHessianSmall_of_two_le [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (h2 : 2 ≤ Module.finrank ℝ E) : SliceRowHessianSmallStatement.{u} E k :=
  sliceRowHessianSmall_of_subsolution_of_two_le h2 heatHessianSubsolution

/-- **The Hessian child of Theorem 15.50 in dimension `≥ 2`, unconditionally.** -/
theorem strongSplittingSliceHessian_of_two_le [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (h2 : 2 ≤ Module.finrank ℝ E) : StrongSplittingSliceHessianStatement.{u} E k :=
  strongSplittingSliceHessian_of_sliceRowHessianSmall (sliceRowHessianSmall_of_two_le h2)

/-- **The time child of Theorem 15.50 in dimension `≥ 2`, unconditionally.** -/
theorem strongSplittingSliceTime_of_two_le [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (h2 : 2 ≤ Module.finrank ℝ E) : StrongSplittingSliceTimeStatement.{u} E k :=
  strongSplittingSliceTime_of_sliceRowHessianSmall (sliceRowHessianSmall_of_two_le h2)

/-- **Theorem 15.50 (slice identities) in dimension `≥ 2`**, over the Euclidean interior
estimate and Hamilton's coordinate-tensor lemma. -/
theorem limitFromStrongSplitting_frontier [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (h2 : 2 ≤ Module.finrank ℝ E) (hEuc : ∀ d : ℕ, EuclideanParabolicInteriorStatement d)
    (htensor : HamiltonChartMetricTensorStatement.{u} E) :
    LimitFromStrongSplittingStatement.{u} E k :=
  limitFromStrongSplitting_of_children
    (strongSplittingSliceCompactness_of_children
      (strongSplittingSliceCoordinateBound_of_children
        (parabolicInteriorChartBound_of_children E hEuc sliceChartLaplacianFormula
          (chartVolumeLower E))
        (ricciFlowChartMetricFamilyBound_of_tensor E htensor)))
    (strongSplittingSliceGram k) (strongSplittingSliceHessian_of_two_le h2)
    (strongSplittingSliceTime_of_two_le h2)

end RicciFlow.Bamler.Structure
