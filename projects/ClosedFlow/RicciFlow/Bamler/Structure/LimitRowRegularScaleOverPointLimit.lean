/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleVaryingAssembly
import RicciFlow.Bamler.Structure.LimitRowRegularScaleTransportProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleDiagonalProof
import RicciFlow.Bamler.Structure.LimitRowRegularScalePointKernelProof
import RicciFlow.Bamler.Structure.RowSlicePointKernelBridgeProof

/-! # The varying-time regular-scale statements over the point-limit child alone

`Transport′` (`limitRowRegularScaleTransport'`) and `Diagonal′` (`limitRowRegularScaleDiagonal'`)
are proved, and `PointKernel′` follows from `PointLimit′`
(`limitRowRegularScalePointKernel'_of_pointLimit`). So `Subconverge′`, `LimitPrecompact′`,
`LimitCompact′` and, via Lane A's bridge, the Theorem 15.80 leaf
`RowSlicePointKernelLimitStatementGen'` all rest on `LimitRowRegularScalePointLimitStatement'`
only. This file uses the on-route direction (point limit ⇒ subconvergence) and never
`limitRowRegularScalePointLimit'_of_subconverge`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Varying-age subconvergence over the point-limit child.** -/
theorem limitRowRegularScaleSubconverge'_of_pointLimit
    (hpl : LimitRowRegularScalePointLimitStatement'.{u} E) :
    LimitRowRegularScaleSubconvergeStatement'.{u} E :=
  limitRowRegularScaleSubconverge'_of_children limitRowRegularScaleTransport'
    (limitRowRegularScalePointKernel'_of_pointLimit hpl)

/-- **Varying-age precompactness over the point-limit child.** -/
theorem limitRowRegularScaleLimitPrecompact'_of_pointLimit
    (hpl : LimitRowRegularScalePointLimitStatement'.{u} E) :
    LimitRowRegularScaleLimitPrecompactStatement'.{u} E :=
  limitRowRegularScaleLimitPrecompact'_of_leaves limitRowRegularScaleTransport'
    (limitRowRegularScalePointKernel'_of_pointLimit hpl) limitRowRegularScaleDiagonal'

/-- **Varying-age compact capture over the point-limit child.** -/
theorem limitRowRegularScaleLimitCompact'_of_pointLimit
    (hpl : LimitRowRegularScalePointLimitStatement'.{u} E) :
    LimitRowRegularScaleLimitCompactStatement'.{u} E :=
  limitRowRegularScaleLimitCompact'_of_leaves limitRowRegularScaleTransport'
    (limitRowRegularScalePointKernel'_of_pointLimit hpl) limitRowRegularScaleDiagonal'

/-- **The Theorem 15.80 point-kernel leaf over the point-limit child** (Lane A's bridge). -/
theorem rowSlicePointKernelLimitGen'_of_pointLimit {n k Δ : ℕ}
    (hpl : LimitRowRegularScalePointLimitStatement'.{u} E) :
    RowSlicePointKernelLimitStatementGen'.{u} E n k Δ :=
  rowSlicePointKernelLimitGen'_of_subconverge (limitRowRegularScaleSubconverge'_of_pointLimit hpl)

end RicciFlow.Bamler.Structure
