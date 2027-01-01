/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularStarClosed
import RicciFlow.Bamler.Structure.ChartBlowupRescaledEquationAssembly

/-! # `ℛ ⊆ ℛ*` on limit rows, unconditional

Bamler III, arXiv:2009.03243v2, Theorem 15.45(c)′ and l.5017 (`Δ = 1`). Lane C proves the
universe-general chart Gaussian `chartKernelNashLocalU`
(`ChartBlowupRescaledEquationAssembly.lean`); with `limitRowRegularStar_of_chartKernelNashLocalU`
(`LimitRowRegularStarClosed.lean`) this gives `ℛ ⊆ ℛ*` on the windows of every limit row, and
the primed small-scale lower bound.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 15.45(c)′, lower half**, with no open children. -/
theorem nashSmallScaleLowerBound'_proved [NeZero (Module.finrank ℝ E)] :
    NashSmallScaleLowerBoundStatement'.{u} E :=
  nashSmallScaleLowerBound'_of_chartKernelNashLocalU chartKernelNashLocalU nashSmoothSetChartDim'

/-- **`ℛ ⊆ ℛ*` on the windows of limit rows**, with no open children. -/
theorem limitRowRegularStar : LimitRowRegularStarStatement.{u} E :=
  limitRowRegularStar_of_chartKernelNashLocalU E chartKernelNashLocalU.{u}

end RicciFlow.Bamler.Structure
