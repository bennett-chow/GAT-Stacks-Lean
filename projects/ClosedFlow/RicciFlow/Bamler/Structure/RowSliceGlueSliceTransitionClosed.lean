/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGlueChartN4Bridges
import RicciFlow.Analysis.Calculus.SolvedFieldCPConvergenceProof
import RicciFlow.Analysis.ODE.UniformFlowCPBoundProof

/-! # The glue slice transitions, closed

Both generic `C^p` children of `rowSliceGlueSliceTransitionGen_of_children` are now proved
(`solvedFieldCPConvergence`, `uniformFlowCPBound`). This file records the consequences:

* `rowSliceGlueSliceTransitionGen`: `RowSliceGlueSliceTransitionStatementGen E n k Δ`,
  unconditional;
* `rowSliceGluePotentialRegularChart`, `rowSliceGluePotentialTests`: Lane B's `n = 4` chart
  children, unconditional;
* `rowSliceRegularCore_of_coreTendsto'`: Lane B's regular core over the single remaining
  input `LimitRowGlueMapsCoreTendstoStatement E`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The slice transitions, unconditional.** -/
theorem rowSliceGlueSliceTransitionGen {n k Δ : ℕ} :
    RowSliceGlueSliceTransitionStatementGen.{u} E n k Δ :=
  rowSliceGlueSliceTransitionGen_of_children
    RicciFlow.Analysis.Calculus.solvedFieldCPConvergence.{0}
    RicciFlow.Analysis.ODE.uniformFlowCPBound.{0}

/-- **Lane B's `n = 4` potential regular-chart child, unconditional.** -/
theorem rowSliceGluePotentialRegularChart {k Δ : ℕ} :
    RowSliceGluePotentialRegularChartStatement.{u} E k Δ :=
  rowSliceGluePotentialRegularChart_of_sliceTransition rowSliceGlueSliceTransitionGen

/-- **Lane B's `n = 4` test convergence child, unconditional.** -/
theorem rowSliceGluePotentialTests {k Δ : ℕ} :
    RowSliceGluePotentialTestsStatement.{u} E k Δ :=
  rowSliceGluePotentialTests_of_sliceTransition rowSliceGlueSliceTransitionGen

/-- **Lane B's regular core over the gluing core with point convergence alone.** -/
theorem rowSliceRegularCore_of_coreTendsto' {k Δ : ℕ}
    (h1 : LimitRowGlueMapsCoreTendstoStatement.{u} E) :
    RowSliceRegularCoreStatement.{u} E k Δ :=
  rowSliceRegularCore_of_coreTendsto_sliceTransition h1 rowSliceGlueSliceTransitionGen

end RicciFlow.Bamler.Structure
