import RicciFlow.Bamler.Structure.PerelmanLaplacianLocalPullProof

/-! J670 axiom check: (n2a) Laplacian naturality, (c1), (c12), and (Sc-i-c) over (c3). -/

set_option autoImplicit false
open RicciFlow.Bamler.Structure

#print axioms laplacianLocalPullAt
#print axioms perelmanBracketJetNaturality
/-- (n2a) at the universes used by `perelmanJetLaplacian_of_children`. -/
example : LaplacianLocalPullAtStatement.{0, 0, 0, 0} := laplacianLocalPullAt
#print axioms perelmanBracketChartC2Tendsto
#print axioms thm1569ChartSliceBracket_of_c3
