/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoProof

/-! Audit: `Lem_weak_bckwds_pseudo` over its children (Lane C). The closing theorem takes
`WorkingAssumptionStatement E 2`, `SplitConeLimitStatementGen' E n (n - 2) 1 2` and
`WeakBckwdsConeEntropyNonnegStatement E` as hypotheses; the axioms below must be the
standard three only. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure RicciFlow.Analysis.Heat.Evolving

#check @lemWeakBckwdsPseudo_of_children
#check @WeakBckwdsConeEntropyNonnegStatement
#print axioms lemWeakBckwdsPseudo_of_children
#print axioms weakBckwds_subseq_of_children
#print axioms IsEvolvingHeatKernel.restrict_of_collar
#print axioms volumeRateWithin_eq_of_collar
#print axioms ClosedUnitRicciSource.weakBckwdsRow
#print axioms EuclideanChartsConverge.comp
#print axioms SplitCoordinatesConverge.comp
