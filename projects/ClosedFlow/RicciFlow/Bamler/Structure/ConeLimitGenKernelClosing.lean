/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRadiusTailTwoClosing
import RicciFlow.Bamler.Structure.LimitRowRegularScaleOverPointLimitProved

/-! # Theorem 15.80 Gen′ at `Δ = 2, 3` with the point-kernel chart leaf discharged

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_limit_from_almost_cone`. A's
chart leaf `hker` (`RowSlicePointKernelLimitStatementGen'`) is `rowSlicePointKernelLimitGen'`
(proved through `PointLimit′`), so the closings at `Δ = 2` and `Δ = 3` rest on A's two remaining
chart leaves `hcore`, `hloc` only.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 2) 1 2`** over `hcore`, `hloc` only. -/
theorem splitConeLimitStatementGen'_two_of_coreLoc
    (hcore : ∀ n, RowSliceChartCoreStatementGen'.{u} E n (n - 2) 2)
    (hloc : ∀ n, RowSliceCoreLocalChartsStatementGen'.{u} E n (n - 2) 2) :
    ∀ n : ℕ, n - 2 + 2 = n → SplitConeLimitStatementGen.{u} E n (n - 2) 1 2 :=
  splitConeLimitStatementGen'_two_of_chartLeaves' hcore (fun _ => rowSlicePointKernelLimitGen')
    hloc

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 3) 2 3`** over `hcore`, `hloc` only. -/
theorem splitConeLimitStatementGen'_three_of_coreLoc
    (hcore : ∀ n, RowSliceChartCoreStatementGen'.{u} E n (n - 3) 3)
    (hloc : ∀ n, RowSliceCoreLocalChartsStatementGen'.{u} E n (n - 3) 3) :
    ∀ n : ℕ, n - 3 + 3 = n → SplitConeLimitStatementGen.{u} E n (n - 3) 2 3 :=
  splitConeLimitStatementGen'_three_of_chartLeaves' hcore (fun _ => rowSlicePointKernelLimitGen')
    hloc

end RicciFlow.Bamler.Structure
