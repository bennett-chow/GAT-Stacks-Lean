/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenShellConeClosing
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxChartChildren
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxPresentation
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxParallelClosed

/-! # Theorem 15.80 in dimension `n` at the use sites, over the row-maximal slice children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_limit_from_almost_cone`
(Theorem 15.80). The row-maximal static slice instances at `(k, Δ) = (n - 2, 2)` and
`(n - 3, 3)`, and `splitConeLimitStatementGen'_two_of_rowMaximal` /
`_three_of_rowMaximal` (`ConeLimitGenShellConeClosing`) with them. Ricci flatness is
proved (`rowSliceRicciFlatGen`), and the splitting is proved over the setting-free local
de Rham splitting `ParallelCoordinatesLocalSplitStatementGen'`
(`rowSliceSplittingGen_of_parallelSplit`).
The open inputs are the presentation, that splitting statement and the curvature-radius tail
(at `Δ = 2` the Claim tail, at `Δ = 3` the WA stratification tail).
No hypothesis mentions centred static limits, weak backward pseudolocality, Corollary 17.2,
or a uniform statement.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The row-maximal static slice at `(n - 2, 2)`, for every `n`**, over the presentation,
the splitting and the level-two radius tail. -/
theorem rowMaximalStaticSliceGen_two
    (hpres : ∀ n, RowSlicePresentationStatementGen'.{u} E n (n - 2) 2)
    (hsplit : ∀ n, RowSliceSplittingStatementGen'.{u} E n (n - 2))
    (htail : ∀ n, RowSliceRadiusTailStatementGen'.{u} E n (n - 2) 2) :
    ∀ n, RowMaximalStaticSliceStatementGen.{u} E n (n - 2) 2 := fun n =>
  rowMaximalStaticSliceGen_of_children (hpres n) rowSliceRicciFlatGen (hsplit n) (htail n)

/-- **The row-maximal static slice at `(n - 3, 3)`, for every `n`**, over the presentation,
the splitting and the WA radius tail at `Δ = 3`. -/
theorem rowMaximalStaticSliceGen_three
    (hpres : ∀ n, RowSlicePresentationStatementGen'.{u} E n (n - 3) 3)
    (hsplit : ∀ n, RowSliceSplittingStatementGen'.{u} E n (n - 3))
    (htailWA : ∀ n, RowSliceRadiusTailWAStatementGen'.{u} E n 3) :
    ∀ n, RowMaximalStaticSliceStatementGen.{u} E n (n - 3) 3 := fun n =>
  rowMaximalStaticSliceGen_of_children (hpres n) rowSliceRicciFlatGen (hsplit n)
    (rowSliceRadiusTailGen'_of_WA le_rfl (htailWA n))

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 2) 1 2`** (unfolded), over the row-slice
presentation, splitting and level-two radius tail. -/
theorem splitConeLimitStatementGen'_two_of_rowMaxChildren
    (hpres : ∀ n, RowSlicePresentationStatementGen'.{u} E n (n - 2) 2)
    (hsplit : ∀ n, RowSliceSplittingStatementGen'.{u} E n (n - 2))
    (htail : ∀ n, RowSliceRadiusTailStatementGen'.{u} E n (n - 2) 2) :
    ∀ n : ℕ, n - 2 + 2 = n → SplitConeLimitStatementGen.{u} E n (n - 2) 1 2 :=
  splitConeLimitStatementGen'_two_of_rowMaximal (rowMaximalStaticSliceGen_two hpres hsplit htail)

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 3) 2 3`** (unfolded), over the row-slice
presentation, splitting and WA radius tail at `Δ = 3`. -/
theorem splitConeLimitStatementGen'_three_of_rowMaxChildren
    (hpres : ∀ n, RowSlicePresentationStatementGen'.{u} E n (n - 3) 3)
    (hsplit : ∀ n, RowSliceSplittingStatementGen'.{u} E n (n - 3))
    (htailWA : ∀ n, RowSliceRadiusTailWAStatementGen'.{u} E n 3) :
    ∀ n : ℕ, n - 3 + 3 = n → SplitConeLimitStatementGen.{u} E n (n - 3) 2 3 :=
  splitConeLimitStatementGen'_three_of_rowMaximal
    (rowMaximalStaticSliceGen_three hpres hsplit htailWA)

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 2) 1 2`** (unfolded), over the presentation,
the local de Rham splitting in dimension `n` and the level-two radius tail. -/
theorem splitConeLimitStatementGen'_two_of_rowMaxLeaves
    (hpres : ∀ n, RowSlicePresentationStatementGen'.{u} E n (n - 2) 2)
    (hpar : ∀ n, ParallelCoordinatesLocalSplitStatementGen'.{u} n (n - 2))
    (htail : ∀ n, RowSliceRadiusTailStatementGen'.{u} E n (n - 2) 2) :
    ∀ n : ℕ, n - 2 + 2 = n → SplitConeLimitStatementGen.{u} E n (n - 2) 1 2 :=
  splitConeLimitStatementGen'_two_of_rowMaxChildren hpres
    (fun n => rowSliceSplittingGen_of_parallelSplit (hpar n)) htail

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 3) 2 3`** (unfolded), over the presentation,
the local de Rham splitting in dimension `n` and the WA radius tail at `Δ = 3`. -/
theorem splitConeLimitStatementGen'_three_of_rowMaxLeaves
    (hpres : ∀ n, RowSlicePresentationStatementGen'.{u} E n (n - 3) 3)
    (hpar : ∀ n, ParallelCoordinatesLocalSplitStatementGen'.{u} n (n - 3))
    (htailWA : ∀ n, RowSliceRadiusTailWAStatementGen'.{u} E n 3) :
    ∀ n : ℕ, n - 3 + 3 = n → SplitConeLimitStatementGen.{u} E n (n - 3) 2 3 :=
  splitConeLimitStatementGen'_three_of_rowMaxChildren hpres
    (fun n => rowSliceSplittingGen_of_parallelSplit (hpar n)) htailWA

/-- **The row-maximal static slice at `(n - 2, 2)` over the leaves**: A's three chart drafts
(`RowSliceGenCharts`), the local de Rham splitting and the level-two radius tail. -/
theorem rowMaximalStaticSliceGen_two_of_leaves
    (hcore : ∀ n, RowSliceChartCoreStatementGen'.{u} E n (n - 2) 2)
    (hker : ∀ n, RowSlicePointKernelLimitStatementGen'.{u} E n (n - 2) 2)
    (hloc : ∀ n, RowSliceCoreLocalChartsStatementGen'.{u} E n (n - 2) 2)
    (hpar : ∀ n, ParallelCoordinatesLocalSplitStatementGen'.{u} n (n - 2))
    (htail : ∀ n, RowSliceRadiusTailStatementGen'.{u} E n (n - 2) 2) :
    ∀ n, RowMaximalStaticSliceStatementGen.{u} E n (n - 2) 2 :=
  rowMaximalStaticSliceGen_two
    (fun n => rowSlicePresentationGen_of_leaves (hcore n) (hker n) (hloc n))
    (fun n => rowSliceSplittingGen_of_parallelSplit (hpar n)) htail

/-- **The row-maximal static slice at `(n - 3, 3)` over the leaves**: A's three chart drafts,
the local de Rham splitting and the WA radius tail at `Δ = 3`. -/
theorem rowMaximalStaticSliceGen_three_of_leaves
    (hcore : ∀ n, RowSliceChartCoreStatementGen'.{u} E n (n - 3) 3)
    (hker : ∀ n, RowSlicePointKernelLimitStatementGen'.{u} E n (n - 3) 3)
    (hloc : ∀ n, RowSliceCoreLocalChartsStatementGen'.{u} E n (n - 3) 3)
    (hpar : ∀ n, ParallelCoordinatesLocalSplitStatementGen'.{u} n (n - 3))
    (htailWA : ∀ n, RowSliceRadiusTailWAStatementGen'.{u} E n 3) :
    ∀ n, RowMaximalStaticSliceStatementGen.{u} E n (n - 3) 3 :=
  rowMaximalStaticSliceGen_three
    (fun n => rowSlicePresentationGen_of_leaves (hcore n) (hker n) (hloc n))
    (fun n => rowSliceSplittingGen_of_parallelSplit (hpar n)) htailWA

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 2) 1 2`** (unfolded) over the leaves. -/
theorem splitConeLimitStatementGen'_two_of_rowMaxChartLeaves
    (hcore : ∀ n, RowSliceChartCoreStatementGen'.{u} E n (n - 2) 2)
    (hker : ∀ n, RowSlicePointKernelLimitStatementGen'.{u} E n (n - 2) 2)
    (hloc : ∀ n, RowSliceCoreLocalChartsStatementGen'.{u} E n (n - 2) 2)
    (hpar : ∀ n, ParallelCoordinatesLocalSplitStatementGen'.{u} n (n - 2))
    (htail : ∀ n, RowSliceRadiusTailStatementGen'.{u} E n (n - 2) 2) :
    ∀ n : ℕ, n - 2 + 2 = n → SplitConeLimitStatementGen.{u} E n (n - 2) 1 2 :=
  splitConeLimitStatementGen'_two_of_rowMaximal
    (rowMaximalStaticSliceGen_two_of_leaves hcore hker hloc hpar htail)

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 3) 2 3`** (unfolded) over the leaves. -/
theorem splitConeLimitStatementGen'_three_of_rowMaxChartLeaves
    (hcore : ∀ n, RowSliceChartCoreStatementGen'.{u} E n (n - 3) 3)
    (hker : ∀ n, RowSlicePointKernelLimitStatementGen'.{u} E n (n - 3) 3)
    (hloc : ∀ n, RowSliceCoreLocalChartsStatementGen'.{u} E n (n - 3) 3)
    (hpar : ∀ n, ParallelCoordinatesLocalSplitStatementGen'.{u} n (n - 3))
    (htailWA : ∀ n, RowSliceRadiusTailWAStatementGen'.{u} E n 3) :
    ∀ n : ℕ, n - 3 + 3 = n → SplitConeLimitStatementGen.{u} E n (n - 3) 2 3 :=
  splitConeLimitStatementGen'_three_of_rowMaximal
    (rowMaximalStaticSliceGen_three_of_leaves hcore hker hloc hpar htailWA)

/-- **The row-maximal static slice at `(n - 2, 2)`, for every `n`**, over A's three chart
drafts and the level-two radius tail (the local de Rham splitting is proved,
`parallelCoordinatesLocalSplitGen`). -/
theorem rowMaximalStaticSliceGen_two_of_chartLeaves
    (hcore : ∀ n, RowSliceChartCoreStatementGen'.{u} E n (n - 2) 2)
    (hker : ∀ n, RowSlicePointKernelLimitStatementGen'.{u} E n (n - 2) 2)
    (hloc : ∀ n, RowSliceCoreLocalChartsStatementGen'.{u} E n (n - 2) 2)
    (htail : ∀ n, RowSliceRadiusTailStatementGen'.{u} E n (n - 2) 2) :
    ∀ n, RowMaximalStaticSliceStatementGen.{u} E n (n - 2) 2 :=
  rowMaximalStaticSliceGen_two_of_leaves hcore hker hloc
    (fun n => parallelCoordinatesLocalSplitGen n (n - 2)) htail

/-- **The row-maximal static slice at `(n - 3, 3)`, for every `n`**, over A's three chart
drafts and the WA radius tail at `Δ = 3`. -/
theorem rowMaximalStaticSliceGen_three_of_chartLeaves
    (hcore : ∀ n, RowSliceChartCoreStatementGen'.{u} E n (n - 3) 3)
    (hker : ∀ n, RowSlicePointKernelLimitStatementGen'.{u} E n (n - 3) 3)
    (hloc : ∀ n, RowSliceCoreLocalChartsStatementGen'.{u} E n (n - 3) 3)
    (htailWA : ∀ n, RowSliceRadiusTailWAStatementGen'.{u} E n 3) :
    ∀ n, RowMaximalStaticSliceStatementGen.{u} E n (n - 3) 3 :=
  rowMaximalStaticSliceGen_three_of_leaves hcore hker hloc
    (fun n => parallelCoordinatesLocalSplitGen n (n - 3)) htailWA

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 2) 1 2`** (unfolded), over A's three chart
drafts and the level-two radius tail. -/
theorem splitConeLimitStatementGen'_two_of_chartLeaves
    (hcore : ∀ n, RowSliceChartCoreStatementGen'.{u} E n (n - 2) 2)
    (hker : ∀ n, RowSlicePointKernelLimitStatementGen'.{u} E n (n - 2) 2)
    (hloc : ∀ n, RowSliceCoreLocalChartsStatementGen'.{u} E n (n - 2) 2)
    (htail : ∀ n, RowSliceRadiusTailStatementGen'.{u} E n (n - 2) 2) :
    ∀ n : ℕ, n - 2 + 2 = n → SplitConeLimitStatementGen.{u} E n (n - 2) 1 2 :=
  splitConeLimitStatementGen'_two_of_rowMaximal
    (rowMaximalStaticSliceGen_two_of_chartLeaves hcore hker hloc htail)

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 3) 2 3`** (unfolded), over A's three chart
drafts and the WA radius tail at `Δ = 3`. -/
theorem splitConeLimitStatementGen'_three_of_chartLeaves
    (hcore : ∀ n, RowSliceChartCoreStatementGen'.{u} E n (n - 3) 3)
    (hker : ∀ n, RowSlicePointKernelLimitStatementGen'.{u} E n (n - 3) 3)
    (hloc : ∀ n, RowSliceCoreLocalChartsStatementGen'.{u} E n (n - 3) 3)
    (htailWA : ∀ n, RowSliceRadiusTailWAStatementGen'.{u} E n 3) :
    ∀ n : ℕ, n - 3 + 3 = n → SplitConeLimitStatementGen.{u} E n (n - 3) 2 3 :=
  splitConeLimitStatementGen'_three_of_rowMaximal
    (rowMaximalStaticSliceGen_three_of_chartLeaves hcore hker hloc htailWA)

end RicciFlow.Bamler.Structure
