/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueMapsCoreTendsto

/-! # The regular core over the local atlas, the gluing and the slice children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

`rowSliceRegularCore_of_glue` proves `RowSliceRegularCoreStatement E k Δ` from
`rowSliceRegularCore_of_glueChildren`, with its first child
`LimitRowGlueMapsCoreTendstoStatement E` proved by `limitRowGlueMapsCoreTendsto_of_children`.
It rests on four named children:

* `LimitRowGlueLocalAtlasTendstoStatement E` (local maps with point convergence);
* `LimitRowGlueLocalGluedStatement E` (centre-of-mass gluing);
* `RowSliceGlueMetricStatement E k Δ` (slice metric convergence);
* `RowSliceGluePotentialStatement E k Δ` (limit potential, potential and test convergence).

Composition only.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The regular core over the local atlas, the gluing and the two slice children.** -/
theorem rowSliceRegularCore_of_glue {k Δ : ℕ}
    (hloc : LimitRowGlueLocalAtlasTendstoStatement.{u} E)
    (hglued : LimitRowGlueLocalGluedStatement.{u} E)
    (hmetric : RowSliceGlueMetricStatement.{u} E k Δ)
    (hpot : RowSliceGluePotentialStatement.{u} E k Δ) :
    RowSliceRegularCoreStatement.{u} E k Δ :=
  rowSliceRegularCore_of_glueChildren (limitRowGlueMapsCoreTendsto_of_children hloc hglued)
    hmetric hpot

end RicciFlow.Bamler.Structure
