/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.IsometrySubconvergence
import RicciFlow.Analysis.Manifold.ChartReadLimit
import RicciFlow.Bamler.Structure.CodimTwoSlicePreimagePointCapture

/-! # Check: the pointwise preimage subsequence step

Axiom closure of the generic isometry bootstrap with two limits and compact values, and of the
generic `C^∞` subconvergence of isometries.
-/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.isometryDerivBounds_of_mapsTo
#print axioms RicciFlow.Analysis.exists_isometry_subseq_cInf
#print axioms RicciFlow.Analysis.exists_isometry_subseq_cInf_of_eq
#print axioms RicciFlow.Analysis.Manifold.localReadConvergenceAt_of_chart_read
#print axioms RicciFlow.Analysis.Manifold.localReadConvergenceAt_of_chart_read_of_eq
#print axioms RicciFlow.Analysis.Manifold.inner_eq_of_chart_read_isometry
#print axioms RicciFlow.Bamler.Structure.LimitRowSpacetimeMapsAlong'.exists_slice_read_smooth
#print axioms RicciFlow.Bamler.Structure.codimTwoSlicePreimagePointSubseq_of_capture
