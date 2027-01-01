/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560CutoffSmoothingChildren
import RicciFlow.Analysis.Manifold.GaugeLipschitzConvolution

/-! # Audit (Claude A): children of the Lemma 15.27(b) smoothing step -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure RicciFlow.Analysis.GaugeLipschitz

#print axioms smoothGradientTimeBoundsComp
#print axioms exists_contMDiff_eventuallyEq_of_contMDiffOn
#print axioms funDerivNorm_one_congr
#print axioms funDerivNorm_one_comp
#print axioms uniqueDiffWithinAt_of_mem_nhdsWithin
#print axioms abs_normed_convolution_sub_le
#print axioms exists_contDiff_approx_of_abs_sub_le
#print axioms abs_fderiv_apply_le_of_abs_sub_le
#print axioms exists_contDiff_approx_spaceTime
