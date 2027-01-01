/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGluePotentialChart

/-! # The regular core over the gluing core and the regular-chart children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

`rowSliceRegularCore_of_tendsto_chartChildren` proves `RowSliceRegularCoreStatement E k Δ` from
`rowSliceRegularCore_of_glueChildren`, with its metric child proved by
`rowSliceGlueMetric_of_regularChart` and its potential child by
`rowSliceGluePotential_of_children`. It rests on four named children:

* `LimitRowGlueMapsCoreTendstoStatement E` (the gluing core with point convergence);
* `RowSliceGlueMetricRegularChartStatement E k Δ` (slice metric convergence in regular charts);
* `RowSliceGluePotentialRegularChartStatement E k Δ` (the limit potential and its convergence in
  regular charts);
* `RowSliceGluePotentialTestsStatement E k Δ` (test convergence to `v^∞ dg^∞_{-a}`).

Composition only.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The regular core over the gluing core and the three regular-chart children.** -/
theorem rowSliceRegularCore_of_tendsto_chartChildren {k Δ : ℕ}
    (h1 : LimitRowGlueMapsCoreTendstoStatement.{u} E)
    (hmetric : RowSliceGlueMetricRegularChartStatement.{u} E k Δ)
    (hpot : RowSliceGluePotentialRegularChartStatement.{u} E k Δ)
    (htests : RowSliceGluePotentialTestsStatement.{u} E k Δ) :
    RowSliceRegularCoreStatement.{u} E k Δ :=
  rowSliceRegularCore_of_glueChildren h1 (rowSliceGlueMetric_of_regularChart hmetric)
    (rowSliceGluePotential_of_children hpot htests)

end RicciFlow.Bamler.Structure
