import RicciFlow.Bamler.Structure.PerelmanJetReplacementProof

/-! J662 axiom check: (n2b) chart-centre Laplacian formula and the `2`-jet replacement tools. -/

set_option autoImplicit false
open RicciFlow.Bamler.Structure

#print axioms exists_isOpen_contMDiffOn_two_of_contMDiffAt
#print axioms jet2_snd_snd_apply
#print axioms chartCentreLaplacianJet
#print axioms laplacian_eq_of_chartJet2_eq
#print axioms jet2_quadratic
#print axioms exists_contMDiff_chartJet2_eq
#print axioms exists_contMDiff_chartJet2_eq_laplacian_eq
#print axioms perelmanBracketJetNaturality_of_n2a
/-- (n2b) at the universes used by `perelmanJetLaplacian_of_children`. -/
example : ChartCentreLaplacianJetStatement.{0, 0} := chartCentreLaplacianJet
