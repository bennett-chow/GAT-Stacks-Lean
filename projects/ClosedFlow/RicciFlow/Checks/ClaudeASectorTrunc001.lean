/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173ConeSectorTruncationProof

/-! # Axiom audit for `Prop173ConeSectorTruncationProof.lean` -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms exists_diagonal_seq
#print axioms nSplitConeMeasure_vertex_small
#print axioms nSplitConeMeasure_closedBall_lt_top
#print axioms nSectorTrunc_measurableEmbedding
#print axioms nSectorRowMeasure_restrict
#print axioms nConeSectorTruncationGen_of_children
#print axioms nConeSectorTestsGen_of_truncation_children
