/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowRegularScaleProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleGeneral

/-! # The bad-row regular-scale children as corollaries of the limit-row statements

The frozen Lane C children `CodimTwoBadRowRegularScaleSubconvergeStatement E n` and
`CodimTwoBadRowRegularScaleLimitCompactStatement E n`
(`CodimTwoBadRowRegularScaleProof.lean`) are the bad-row instances, at ages `a ∈ (1, 2)`, of
the general limit-row statements of `LimitRowRegularScaleGeneral.lean`: a bad-row slab limit is
a limit-row slab limit of `fun i => (X i).toLimitRow` (`isLimitRowSlabLimit_of_isBadRowSlabLimit`,
by `rfl`) and the bad-row potential is the kernel potential of the pole (`rfl`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The frozen subconvergence child from the general limit-row statement.** -/
theorem codimTwoBadRowRegularScaleSubconverge_of_general {n : ℕ}
    (h : LimitRowRegularScaleSubconvergeStatement.{u} E) :
    CodimTwoBadRowRegularScaleSubconvergeStatement.{u} E n := by
  intro _ _ Y X htol φ R C hX a ha ρ hρ κ hκ x hx
  exact h Y (fun i => (X i).toLimitRow) htol φ R C
    (isLimitRowSlabLimit_of_isBadRowSlabLimit hX) a (zero_lt_one.trans ha.1) ρ hρ κ hκ x hx

/-- **The frozen compact-capture child from the general limit-row statement.** -/
theorem codimTwoBadRowRegularScaleLimitCompact_of_general {n : ℕ}
    (h : LimitRowRegularScaleLimitCompactStatement.{u} E) :
    CodimTwoBadRowRegularScaleLimitCompactStatement.{u} E n := by
  intro _ hdim Y X htol φ R C hX a ha ρ hρ
  subst hdim
  exact h Y (fun i => (X i).toLimitRow) htol φ R C
    (isLimitRowSlabLimit_of_isBadRowSlabLimit hX) a (zero_lt_one.trans ha.1) ρ hρ

/-- **The frozen compact-capture child over the two general children** (limits lie in the slice
manifold; the limits are relatively compact there). -/
theorem codimTwoBadRowRegularScaleLimitCompact_of_generalChildren {n : ℕ}
    (hslice : LimitRowRegularScaleLimitSliceStatement.{u} E)
    (hpre : LimitRowRegularScaleLimitPrecompactStatement.{u} E) :
    CodimTwoBadRowRegularScaleLimitCompactStatement.{u} E n :=
  codimTwoBadRowRegularScaleLimitCompact_of_general
    (limitRowRegularScaleLimitCompact_of_children hslice hpre)

end RicciFlow.Bamler.Structure
