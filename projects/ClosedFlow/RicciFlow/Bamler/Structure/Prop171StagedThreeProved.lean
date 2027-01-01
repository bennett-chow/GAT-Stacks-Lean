/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171OtherDimensionsStagedThree
import RicciFlow.Bamler.Structure.Prop173ConeSectorGen
import RicciFlow.Bamler.Structure.NConeSectorMeasureProof
import RicciFlow.Bamler.Structure.NConeSectorFixedTruncationProof
import RicciFlow.Analysis.Manifold.ArcLengthCircleProof
import RicciFlow.Analysis.Manifold.PullbackMetricTransferProof

/-! # `hStaged` of `prop171OtherDimensionsStaged''_three_of_children`, proved

The binder `hStaged` (∀ `n ≥ 2`, `n ≠ 4`, the staged `N`-split cone-link charts at `Δ = 3` in
`EuclideanSpace ℝ (Fin n)`) of `prop171OtherDimensionsStaged''_three_of_children`
(`Prop171OtherDimensionsStagedThree.lean`) holds in every dimension with no hypotheses, by the
same general-`n` sector route that the `n = 4` closure `twoSplitConeLinkCharts_closed` uses:
`nSplitConeLinkChartsStagedGen_three_of_sector` over the proved arc-length circle, pullback metric
transfer, sector measure and sector truncation statements.
-/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

open RicciFlow.Analysis.Manifold

/-- **The staged cone-link charts at `Δ = 3` in every dimension** (no hypotheses). -/
theorem nSplitConeLinkChartsStagedGen_three_euclidean (n : ℕ) :
    NSplitConeLinkChartsStagedStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n 3 :=
  nSplitConeLinkChartsStagedGen_three_of_sector n arcLengthCircleStatement pullbackMetricTransfer
    (nConeSectorMeasureGen_proved n) (nConeSectorTruncationGen_proved n)

/-- **`hStaged` of `prop171OtherDimensionsStaged''_three_of_children`, discharged.** -/
theorem prop171StagedThree_hStaged : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
    NSplitConeLinkChartsStagedStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n 3 :=
  fun n _ _ => nSplitConeLinkChartsStagedGen_three_euclidean n

end RicciFlow.Bamler.Structure
