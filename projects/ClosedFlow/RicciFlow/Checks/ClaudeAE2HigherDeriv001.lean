/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevEuclidPullbackHigherDerivProof

/-! Axiom audit (Claude A): child (E2′) of the flat development, the Euclidean derivative bounds
of order `≥ 2` (Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Lem_weak_bckwds_pseudo`, line 7295), and its helpers. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevEuclidPullbackHigherDerivBound
#print axioms RicciFlow.Bamler.Structure.WbdHigherDeriv.nat_le_infty
#print axioms RicciFlow.Bamler.Structure.WbdHigherDeriv.norm_iteratedFDeriv_apply_le
#print axioms RicciFlow.Bamler.Structure.WbdHigherDeriv.slice_le
#print axioms RicciFlow.Bamler.Structure.WbdHigherDeriv.coord_contDiffAt
#print axioms RicciFlow.Bamler.Structure.WbdHigherDeriv.sym
#print axioms RicciFlow.Bamler.Structure.WbdHigherDeriv.expand
#print axioms RicciFlow.Bamler.Structure.WbdHigherDeriv.quad_bound
#print axioms RicciFlow.Bamler.Structure.WbdHigherDeriv.dual_bound
#print axioms RicciFlow.Bamler.Structure.WbdHigherDeriv.koszul_bound
#print axioms RicciFlow.Bamler.Structure.WbdHigherDeriv.core
