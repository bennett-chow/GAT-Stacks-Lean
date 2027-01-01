/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ForwardWindowHamiltonProof

/-! # Axiom audit for Hamilton's coordinate lemma on the closed forward window

`forwardWindowHamilton` proves `ForwardWindowHamiltonStatement`; the generic one-sided
closed-window lemma is `hamiltonChartMetric_closedWindow`, over the joint bound on a fixed set
`coordinateFlowJointBoundOn`.
-/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.Heat.HamiltonChart.coordinateFlowJointBoundOn
#print axioms RicciFlow.Analysis.Heat.HamiltonChart.hamiltonChartMetric_closedWindow
#print axioms RicciFlow.Bamler.Structure.forwardWindowHamilton
#print axioms RicciFlow.Bamler.Structure.forwardWindowShi
