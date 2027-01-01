/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CaloricLaplacianInteriorBoundProof

/-! # Axiom check: the interior Laplacian bound for caloric functions

`caloricLaplacianInteriorBound` proves `CaloricLaplacianInteriorBoundStatement`
(`RF-30-arxiv-2.tex` l.7128–7129) from the interior order-two estimate
`Bamler.StdParabolic.stdParabolicInteriorModelAt_two`, with no child. Together with
`centredPolePastLaplacianBound_of_interior` this closes `CentredPolePastLaplacianBoundStatement`.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.abs_le_of_hasDerivWithinAt_left
#print axioms RicciFlow.Bamler.Structure.caloricLaplacianInteriorBound
#print axioms RicciFlow.Bamler.Structure.centredPolePastLaplacianBound_of_interior
