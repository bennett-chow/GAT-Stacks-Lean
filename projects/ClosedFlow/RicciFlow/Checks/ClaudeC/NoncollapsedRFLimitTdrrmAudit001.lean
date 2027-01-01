/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrm

/-! # Audit: `Lem_tdrrm` (a), (b) in the Subsection 2.3 setting over four children

Axiom closure of `noncollapsedRFLimitTdrrm_of_children`, of the generic diagonal selection and
of its helpers, and the exact type of the closed statement.
-/

open RicciFlow.Bamler.Structure Bamler.MetricFlow.SmoothConvergence

#check @noncollapsedRFLimitTdrrm_of_children
#print axioms noncollapsedRFLimitTdrrm_of_children
#print axioms tdrrm_pointSelection_of_children
#print axioms tdrrm_zero_of_not_mem
#print axioms isSubseqCurvatureRadius_of_forall
#print axioms exists_subseq_forall_of_diagonal
#print axioms exists_subseq_radiusConvergesAlong
#print axioms radiusConvergesAlong_of_shift
#print axioms Hered.of_shift
