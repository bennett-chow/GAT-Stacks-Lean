/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRadialConvergence
import RicciFlow.Bamler.Structure.ConeLimitGenRadialChartIntegrand

/-! # The radial identities in dimension `n`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (Theorem 15.80, lines 5742–5856). `radialIdentitiesGen_proved`
closes `RadialIdentitiesStatementGen E n k` for every `n` and every `k` (the statement itself
carries `finrank ℝ E = n` and `k < n`), by assembling the window-convergence child
(`radialWindowConvergenceGen_proved`) and the transfer child, the latter closed over the chart
density and chart integrand children.
-/

set_option autoImplicit false
noncomputable section

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The radial identities in dimension `n`, proved** (every `n`, every `k < n`). -/
theorem radialIdentitiesGen_proved {n k : ℕ} : RadialIdentitiesStatementGen.{u} E n k :=
  radialIdentitiesGen_of_window radialWindowConvergenceGen_proved
    (radialWindowTransferGen_of_chartConvergence
      (radialWindowChartConvergenceGen_of_children RadialChartDensityGen.radialChartDensityGen
        RadialChartIntegrandGen.radialChartIntegrandGen))

end RicciFlow.Bamler.Structure
