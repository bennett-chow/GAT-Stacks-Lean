/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171OtherDimensionsStagedThree
import RicciFlow.Bamler.Structure.Prop161Proved

/-! # The staged `hOther` at `Δ = 3`, with `hConeLimG` discharged

`prop171OtherDimensionsStaged''_three_of_children` (`Prop171OtherDimensionsStagedThree.lean`)
takes `hConeLimG` for every `n ≠ 4`. Lane C's `codimTwoConeSliceLimitGen`
(`Prop161Proved.lean`) proves `CodimTwoConeSliceLimitStatementGen E n` in every dimension with
no hypotheses, so the staged `hOther` rests on `hLim` (general `n`), `hStaged` and `hStep`. -/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-- **Staged `hOther` at `Δ = 3` over `hLim`, `hStaged` and `hStep`** (`hConeLimG` proved). -/
theorem prop171OtherDimensionsStaged''_three_of_open
    (hLim : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hStaged : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      NSplitConeLinkChartsStagedStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n 3)
    (hStep : Prop171StaticConeStepThreeStatement.{u}) :
    Prop171OtherDimensionsStagedStatement''.{u} 3 :=
  prop171OtherDimensionsStaged''_three_of_children
    (fun _ _ _ => codimTwoConeSliceLimitGen) hLim hStaged hStep

end RicciFlow.Bamler.Structure
