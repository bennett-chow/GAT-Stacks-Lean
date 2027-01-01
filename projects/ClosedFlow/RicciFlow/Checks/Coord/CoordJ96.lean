/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastPoleValueGenSplit

/-! # Axiom check J96: child A2d `CentredPastPoleValueStatementGen`, split

`CentredPastPoleValueGenSplit.lean`: A2d over the pole Laplacian bound (open child) and the
pole Laplacian decay, the latter proved over A1-Gen.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.centredPastPoleValueGen_of_children
#print axioms RicciFlow.Bamler.Structure.centredPoleLaplacian_eventually_of_chartsGen
#print axioms RicciFlow.Bamler.Structure.centredPolePastLaplacianDecayGen_of_charts
#print axioms RicciFlow.Bamler.Structure.centredPastPoleValueGen_of_boundAndCharts
#print axioms RicciFlow.Bamler.Structure.centredPastLinearCoordinatesGen_of_boundAndCharts

/-- The closure has exactly the frozen type of A2d. -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ)
    (hbd : RicciFlow.Bamler.Structure.CentredPolePastLaplacianBoundStatementGen.{0} E n)
    (hA1 : RicciFlow.Bamler.Structure.CentredPastFlatLimitChartsStatementGen.{0} E n) :
    RicciFlow.Bamler.Structure.CentredPastPoleValueStatementGen.{0} E n :=
  RicciFlow.Bamler.Structure.centredPastPoleValueGen_of_boundAndCharts hbd hA1
