/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSubseqSmooth

/-! # Audit: `ℛ*(κ) ⊆ ℛ*` over subsequence-level children

Axiom closure of `noncollapsedRFLimitSubseqSmoothSubset_of_children` and its helpers, and the
exact type of the closed statement.
-/

open RicciFlow.Bamler.Structure

#check @noncollapsedRFLimitSubseqSmoothSubset_of_children
#print axioms noncollapsedRFLimitSubseqSmoothSubset_of_children
#print axioms Filter.eventually_of_forall_strictMono_exists
#print axioms Bamler.MetricFlow.Correspondence.PointConvergesWithin.of_heq
#print axioms NoncollapsedRFLimit.subseqPoint
#print axioms NoncollapsedRFLimit.pointConvergesWithin_subseq
