import RicciFlow.Analysis.Manifold.CoordNormalGauss

/-! Axiom audit (Chat C): `coordNormalGauss` proves `CoordNormalGaussStatement`, the last open
leaf under (G1), and `paramCenterOfMassSmooth` closes `ParamCenterOfMassSmoothStatement` through
the proved reductions. PaperLean evidence only. -/

open RicciFlow.Analysis.Manifold

#check (coordNormalGauss : CoordNormalGaussStatement)
#check (paramCenterOfMassSmooth : ParamCenterOfMassSmoothStatement)
#print axioms coordNormalGauss
#print axioms paramCenterOfMassSmooth
#print axioms CoordNormalGauss.gauss_identity
#print axioms CoordNormalGauss.eqOn_Icc_of_contDiffOn
#print axioms CoordNormalGauss.exists_coercive_near
#print axioms CoordNormalGauss.geodesic_eq_pos
#print axioms CoordNormalGauss.gauss_exp
