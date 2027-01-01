import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # The full-sequence past tie is vacuous below `maxₙ shiftStart` (Lane C toy)

`CentredLimitPointTieAt C κ s v x` asks, for every row-point sequence `xs` converging within `C`
to `x` at slice time `s` (`CentredLimitPointsConverge`), that the coordinates converge to `v`.
The convergence premise needs slab points `xs n` of time `s` for **every** `n`; row `n` lives on
`[shiftStart n, 0]`. If `s < shiftStart n₀` for one `n₀`, no such sequence exists and the tie holds
for every `v` (`tie_vacuous_below`). This is why (S1′) and (S2′) in
`CentredLimitSpacetimeSplittingSplitChildrenPrime.lean` use the eventual tie.
-/

namespace RicciFlowToy.PastTieVacuous

/-- A sequence of slab times all equal to `s` cannot exist if `s < start n₀`; so any statement
quantified over such sequences (the tie, with any value `v`) holds vacuously. -/
theorem tie_vacuous_below (start : ℕ → ℝ) (s : ℝ) (n₀ : ℕ) (hs : s < start n₀) (Q : Prop) :
    ∀ ts : ∀ n, Set.Icc (start n) (0 : ℝ), (∀ n, (ts n : ℝ) = s) → Q := by
  intro ts hts
  exfalso
  have h := (ts n₀).2.1
  rw [hts n₀] at h
  exact absurd hs (not_lt.2 h)

end RicciFlowToy.PastTieVacuous
