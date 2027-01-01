/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScalePointLimitProved
import RicciFlow.Bamler.Structure.LimitRowRegularScaleOverPointLimit

/-! # The regular-scale package with `PointLimit′` discharged

`limitRowRegularScalePointLimit'` (proved outright) fed to the consumers of
`LimitRowRegularScaleOverPointLimit.lean`. This file is downstream of `PointLimit′`; nothing in
the `PointLimit′` proof imports it.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Subconverge′`, proved.** -/
theorem limitRowRegularScaleSubconverge' : LimitRowRegularScaleSubconvergeStatement'.{u} E :=
  limitRowRegularScaleSubconverge'_of_pointLimit limitRowRegularScalePointLimit'

/-- **`LimitPrecompact′`, proved.** -/
theorem limitRowRegularScaleLimitPrecompact' :
    LimitRowRegularScaleLimitPrecompactStatement'.{u} E :=
  limitRowRegularScaleLimitPrecompact'_of_pointLimit limitRowRegularScalePointLimit'

/-- **`LimitCompact′`, proved.** -/
theorem limitRowRegularScaleLimitCompact' :
    LimitRowRegularScaleLimitCompactStatement'.{u} E :=
  limitRowRegularScaleLimitCompact'_of_pointLimit limitRowRegularScalePointLimit'

/-- **The row-slice point-kernel limit (A's chart leaf `hker`), proved in every `(n, k, Δ)`.** -/
theorem rowSlicePointKernelLimitGen' {n k Δ : ℕ} :
    RowSlicePointKernelLimitStatementGen'.{u} E n k Δ :=
  rowSlicePointKernelLimitGen'_of_pointLimit limitRowRegularScalePointLimit'

end RicciFlow.Bamler.Structure
