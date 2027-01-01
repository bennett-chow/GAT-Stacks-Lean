/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenShellTransport
import RicciFlow.Bamler.Structure.ConeLimitGenShellCutoff
import RicciFlow.Bamler.Structure.ConeLimitGenShellUnitLink

/-! # The dimension-`n` row proper shells, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone`, the Claim (source line 5776): sub-child 3 of the dimension-`n`
almost-cone child, `RowProperShellsStatementGen E n k Δ`, for every `n k Δ`. The mirror of
`rowProperShells_proved` (`ConeChartsBootstrapFourProof`), assembled from the dimension-`n`
children of the `ConeLimitGenShell*` files and the proved dimension-`n` window convergence
`radialWindowConvergenceGen_proved`.
-/

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The dimension-`n` row proper shells, proved** (sub-child 3, source line 5776). -/
theorem rowProperShellsGen_proved {n k Δ : ℕ} : RowProperShellsStatementGen.{u} E n k Δ :=
  rowProperShells_of_childrenGen
    (rowStaticPropagation_of_scalarConvergenceRowsGen rowChartScalarConvergenceRowsGen)
    (rowRadialSplitting_of_childrenGen (rowShellTransportGen n k)
      (rowShellRadialMass_of_childrenGen
        (rowShellParabolicRadialLower_of_radialWindowGen radialWindowConvergenceGen_proved)
        (rowShellKernelConcentration_of_cutoffGen rowCutoffLaplacianGen)))
    (rowEntropyFloorGen n k) rowShellCompactnessGen rowUnitLinkGen

end RicciFlow.Bamler.Structure
