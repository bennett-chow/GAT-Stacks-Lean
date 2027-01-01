/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRadiusTailWA
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxClosing
import RicciFlow.Bamler.Structure.RowSliceGenStatements

/-! # Theorem 15.80 in dimension `n` at `Δ = 3`, with the WA radius tail discharged

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_limit_from_almost_cone`
(Theorem 15.80). With `rowSliceRadiusTailWAGen` (`ConeLimitGenRadiusTailWA`) the closing
theorems `rowMaximalStaticSliceGen_three_of_chartLeaves` and
`splitConeLimitStatementGen'_three_of_chartLeaves` (`ConeLimitGenRowMaxClosing`) rest at
`Δ = 3` only on A's three chart leaves `RowSliceChartCoreStatementGen'`,
`RowSlicePointKernelLimitStatementGen'` and `RowSliceCoreLocalChartsStatementGen'`.

Also: at `Δ = 2` the diagonal radius tail `RowSliceRadiusTailStatementGen' E n k 2` is,
definitionally, A's `RowSliceRadiusTailLevelTwoStatementGen' E n k` (import-clean
`RowSliceGenStatements`).
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At `Δ = 2` the diagonal radius tail is A's level-two radius tail (the Claim). -/
theorem rowSliceRadiusTailGen'_two_iff {n k : ℕ} :
    RowSliceRadiusTailStatementGen'.{u} E n k 2 ↔
      RowSliceRadiusTailLevelTwoStatementGen'.{u} E n k :=
  Iff.rfl

/-- The diagonal radius tail at every `Δ ≥ 3`, in every dimension. -/
theorem rowSliceRadiusTailGen'_of_three_le {n k Δ : ℕ} (hΔ : 3 ≤ Δ) :
    RowSliceRadiusTailStatementGen'.{u} E n k Δ :=
  rowSliceRadiusTailGen'_of_WA hΔ rowSliceRadiusTailWAGen

/-- **The row-maximal static slice at `(n - 3, 3)`, for every `n`**, over A's three chart
leaves only (the WA radius tail is `rowSliceRadiusTailWAGen`). -/
theorem rowMaximalStaticSliceGen_three_of_chartLeaves'
    (hcore : ∀ n, RowSliceChartCoreStatementGen'.{u} E n (n - 3) 3)
    (hker : ∀ n, RowSlicePointKernelLimitStatementGen'.{u} E n (n - 3) 3)
    (hloc : ∀ n, RowSliceCoreLocalChartsStatementGen'.{u} E n (n - 3) 3) :
    ∀ n, RowMaximalStaticSliceStatementGen.{u} E n (n - 3) 3 :=
  rowMaximalStaticSliceGen_three_of_chartLeaves hcore hker hloc
    (fun _ => rowSliceRadiusTailWAGen)

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 3) 2 3`** (unfolded), over A's three chart
leaves only. -/
theorem splitConeLimitStatementGen'_three_of_chartLeaves'
    (hcore : ∀ n, RowSliceChartCoreStatementGen'.{u} E n (n - 3) 3)
    (hker : ∀ n, RowSlicePointKernelLimitStatementGen'.{u} E n (n - 3) 3)
    (hloc : ∀ n, RowSliceCoreLocalChartsStatementGen'.{u} E n (n - 3) 3) :
    ∀ n : ℕ, n - 3 + 3 = n → SplitConeLimitStatementGen.{u} E n (n - 3) 2 3 :=
  splitConeLimitStatementGen'_three_of_chartLeaves hcore hker hloc
    (fun _ => rowSliceRadiusTailWAGen)

end RicciFlow.Bamler.Structure
