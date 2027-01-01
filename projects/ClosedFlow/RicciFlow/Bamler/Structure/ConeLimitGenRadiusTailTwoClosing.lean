/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRadiusTailWAClosing
import RicciFlow.Bamler.Structure.RowSliceGenRadiusTailProof

/-! # Theorem 15.80 in dimension `n` at `Δ = 2`, with the radius tail discharged

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_limit_from_almost_cone`
(Theorem 15.80). A's `rowSliceRadiusTailGen'` (`RowSliceGenRadiusTailProof`, import-clean)
proves the level-two radius tail `RowSliceRadiusTailLevelTwoStatementGen' E n k` for all `n`,
`k`; by `rowSliceRadiusTailGen'_two_iff` it is C's diagonal tail at `Δ = 2`. So the closing
theorems at `(n - 2, 1, 2)` rest only on A's three chart leaves, as at `Δ = 3`.
-/

set_option autoImplicit false

noncomputable section

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The diagonal radius tail at `Δ = 2`, in every dimension (A's level-two tail). -/
theorem rowSliceRadiusTailGen'_two {n k : ℕ} :
    RowSliceRadiusTailStatementGen'.{u} E n k 2 :=
  rowSliceRadiusTailGen'_two_iff.mpr rowSliceRadiusTailGen'

/-- **The row-maximal static slice at `(n - 2, 2)`, for every `n`**, over A's three chart
leaves only. -/
theorem rowMaximalStaticSliceGen_two_of_chartLeaves'
    (hcore : ∀ n, RowSliceChartCoreStatementGen'.{u} E n (n - 2) 2)
    (hker : ∀ n, RowSlicePointKernelLimitStatementGen'.{u} E n (n - 2) 2)
    (hloc : ∀ n, RowSliceCoreLocalChartsStatementGen'.{u} E n (n - 2) 2) :
    ∀ n, RowMaximalStaticSliceStatementGen.{u} E n (n - 2) 2 :=
  rowMaximalStaticSliceGen_two_of_chartLeaves hcore hker hloc
    (fun _ => rowSliceRadiusTailGen'_two)

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 2) 1 2`** (unfolded), over A's three chart
leaves only. -/
theorem splitConeLimitStatementGen'_two_of_chartLeaves'
    (hcore : ∀ n, RowSliceChartCoreStatementGen'.{u} E n (n - 2) 2)
    (hker : ∀ n, RowSlicePointKernelLimitStatementGen'.{u} E n (n - 2) 2)
    (hloc : ∀ n, RowSliceCoreLocalChartsStatementGen'.{u} E n (n - 2) 2) :
    ∀ n : ℕ, n - 2 + 2 = n → SplitConeLimitStatementGen.{u} E n (n - 2) 1 2 :=
  splitConeLimitStatementGen'_two_of_chartLeaves hcore hker hloc
    (fun _ => rowSliceRadiusTailGen'_two)

end RicciFlow.Bamler.Structure
