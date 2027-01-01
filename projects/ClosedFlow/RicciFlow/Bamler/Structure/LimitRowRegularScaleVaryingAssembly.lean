/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleSubconvergeVarying
import RicciFlow.Bamler.Structure.LimitRowRegularScalePrecompactVarying

/-! # The varying-age regular-scale statements over their three leaves, import-clean

The primed statements of `LimitRowRegularScaleStatements.lean` over the three open leaves
`LimitRowRegularScaleTransportStatement' E`, `LimitRowRegularScalePointKernelStatement' E`
(`LimitRowRegularScaleSubconvergeVarying.lean`) and `LimitRowRegularScaleDiagonalStatement' E`
(`LimitRowRegularScalePrecompactVarying.lean`). The limit-slice statement is proved outright
(`limitRowRegularScaleLimitSlice'`).
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Varying-age precompactness over the three leaves.** -/
theorem limitRowRegularScaleLimitPrecompact'_of_leaves
    (htr : LimitRowRegularScaleTransportStatement'.{u} E)
    (hpk : LimitRowRegularScalePointKernelStatement'.{u} E)
    (hdiag : LimitRowRegularScaleDiagonalStatement'.{u} E) :
    LimitRowRegularScaleLimitPrecompactStatement'.{u} E :=
  limitRowRegularScaleLimitPrecompact'_of_children
    (limitRowRegularScaleSubconverge'_of_children htr hpk) hdiag

/-- **Varying-age compact capture over the three leaves.** -/
theorem limitRowRegularScaleLimitCompact'_of_leaves
    (htr : LimitRowRegularScaleTransportStatement'.{u} E)
    (hpk : LimitRowRegularScalePointKernelStatement'.{u} E)
    (hdiag : LimitRowRegularScaleDiagonalStatement'.{u} E) :
    LimitRowRegularScaleLimitCompactStatement'.{u} E :=
  limitRowRegularScaleLimitCompact'_of_children
    (limitRowRegularScaleSubconverge'_of_children htr hpk) hdiag

end RicciFlow.Bamler.Structure
