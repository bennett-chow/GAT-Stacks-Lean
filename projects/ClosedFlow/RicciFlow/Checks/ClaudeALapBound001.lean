/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPolePastLaplacianBoundProof

/-! # Axiom check: A2d-bound over the interior Laplacian child

`centredPolePastLaplacianBound_of_interior` proves `CentredPolePastLaplacianBoundStatement`
(`RF-30-arxiv-2.tex` l.7128–7129) over the single generic child
`CaloricLaplacianInteriorBoundStatement`. `ClosedUnitRicciSource.mem_pstar_of_curvatureRadius`
places time-`T` balls of radius `1/4` in a fixed `P*`-neighbourhood under `r_Rm(p, T) ≥ 1`.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.sqrt_ricci_le_of_isCurvatureRadius_lap
#print axioms RicciFlow.Bamler.Structure.ClosedUnitRicciSource.mem_pstar_of_curvatureRadius
#print axioms RicciFlow.Bamler.Structure.centredPolePastLaplacianBound_of_interior
