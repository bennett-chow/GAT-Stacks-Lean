import RicciFlow.Bamler.Structure.OrthonormalFrameFamilyProof

/-! Axiom check for job J508: (Ls-1) `OrthonormalFrameFamilyStatement` proved. -/

#print axioms RicciFlow.Analysis.Manifold.clm_apply_eq_sum_basis
#print axioms RicciFlow.Analysis.Manifold.bilin_apply_eq_sum_basis
#print axioms RicciFlow.Analysis.Manifold.continuousAt_bilin_apply
#print axioms RicciFlow.Analysis.Manifold.exists_orthonormalFrameFamily
#print axioms RicciFlow.Bamler.Structure.orthonormalFrameFamily
example : RicciFlow.Bamler.Structure.OrthonormalFrameFamilyStatement.{0, 0} :=
  RicciFlow.Bamler.Structure.orthonormalFrameFamily
