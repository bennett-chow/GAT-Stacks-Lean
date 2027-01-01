/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoConeProduced

/-! Audit: `Lem_weak_bckwds_pseudo` over the produced cone limit route (Lane C). The
closing theorems take their children as hypotheses; the axioms below must be the standard
three only. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @WeakBckwdsLinkLengthProducedStatement
#check @WeakBckwdsFlatDevelopmentStatement
#check @FlatConeDevelopmentLinkLengthStatement
#check @lemWeakBckwdsPseudo_of_produced
#check @lemWeakBckwdsPseudo_of_development
#print axioms WeakBckwdsRowHyps.comp
#print axioms WeakBckwdsRowHyps.eventually_slice
#print axioms weakBckwdsConeEntropyNonneg_of_produced
#print axioms lemWeakBckwdsPseudo_of_produced
#print axioms weakBckwdsLinkLengthProduced_of_development
#print axioms lemWeakBckwdsPseudo_of_development
