/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRadiusTailTwoClosing
import RicciFlow.Bamler.Structure.RowSliceGenChartsClosed
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.LimitRowRegularScaleOverPointLimitProved

/-! # Theorem 15.80 in dimension `n` at `Δ = 2` and `Δ = 3`, proved outright

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_limit_from_almost_cone`
(Theorem 15.80). The closings `splitConeLimitStatementGen'_two_of_chartLeaves'` and
`splitConeLimitStatementGen'_three_of_chartLeaves'` rest on three chart leaves:
* `hcore`: A's `rowSliceChartCoreGen'_of_glueCore` over B's `limitRowGlueMapsCoreTendsto'`;
* `hker`: `rowSlicePointKernelLimitGen'` (over the proved point limit);
* `hloc`: A's `rowSliceCoreLocalChartsGen'`.
All three are proved, so both closings hold with no hypotheses.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The row-maximal static slice at `(n - 2, 2)`, for every `n`, proved.** -/
theorem rowMaximalStaticSliceGen_two_proved :
    ∀ n, RowMaximalStaticSliceStatementGen.{u} E n (n - 2) 2 :=
  rowMaximalStaticSliceGen_two_of_chartLeaves'
    (fun _ => rowSliceChartCoreGen'_of_glueCore limitRowGlueMapsCoreTendsto')
    (fun _ => rowSlicePointKernelLimitGen') (fun _ => rowSliceCoreLocalChartsGen')

/-- **Theorem 15.80 `Gen′` at `(n - 2, 1, 2)`, for every `n`, proved.** -/
theorem splitConeLimitStatementGen'_two_proved :
    ∀ n : ℕ, n - 2 + 2 = n → SplitConeLimitStatementGen.{u} E n (n - 2) 1 2 :=
  splitConeLimitStatementGen'_two_of_chartLeaves'
    (fun _ => rowSliceChartCoreGen'_of_glueCore limitRowGlueMapsCoreTendsto')
    (fun _ => rowSlicePointKernelLimitGen') (fun _ => rowSliceCoreLocalChartsGen')

/-- **The row-maximal static slice at `(n - 3, 3)`, for every `n`, proved.** -/
theorem rowMaximalStaticSliceGen_three_proved :
    ∀ n, RowMaximalStaticSliceStatementGen.{u} E n (n - 3) 3 :=
  rowMaximalStaticSliceGen_three_of_chartLeaves'
    (fun _ => rowSliceChartCoreGen'_of_glueCore limitRowGlueMapsCoreTendsto')
    (fun _ => rowSlicePointKernelLimitGen') (fun _ => rowSliceCoreLocalChartsGen')

/-- **Theorem 15.80 `Gen′` at `(n - 3, 2, 3)`, for every `n`, proved.** -/
theorem splitConeLimitStatementGen'_three_proved :
    ∀ n : ℕ, n - 3 + 3 = n → SplitConeLimitStatementGen.{u} E n (n - 3) 2 3 :=
  splitConeLimitStatementGen'_three_of_chartLeaves'
    (fun _ => rowSliceChartCoreGen'_of_glueCore limitRowGlueMapsCoreTendsto')
    (fun _ => rowSlicePointKernelLimitGen') (fun _ => rowSliceCoreLocalChartsGen')

end RicciFlow.Bamler.Structure
