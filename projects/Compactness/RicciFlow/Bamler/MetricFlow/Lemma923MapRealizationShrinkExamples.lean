/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationShrink
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationExamples

/-!
# Non-vacuity of shrinking the realization of Lemma 9.23

`Realization.shrink` (`Lemma923MapRealizationShrink`, Bamler, *Compactness theory of the space of
super Ricci flows*, Inventiones 2023, proof of Lemma 9.23) applied to the realization
`pointRealization` of the constant one-point sequence (`Lemma923MapRealizationExamples`), on the
window `(-1/2, 1/2)`, shrunk to the strictly smaller window `(-1/4, 1/4)`.

- `pointRealizationShrink`: the shrunken realization.
- `pointRealizationShrink_lo_hi`: its window is `(-1/4, 1/4)` (the simp lemmas `shrink_lo`,
  `shrink_hi`), strictly inside the window of `pointRealization`.
- `pointRealizationShrink_exists_isGoodTime`: its countable dense set of good times consists of good
  times of `pointRealization` in `(-1/4, 1/4)` (`Realization.isGoodTime_shrink_iff`), and is
  nonempty.
- `pointRealizationShrink_slice`: its slice maps are those of `pointRealization`
  (`Realization.shrink_slice`).
-/

open Set

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

/-- **`pointRealization` shrunk to the window `(-1/4, 1/4)`**, keeping its neighbourhood of the
centre (the whole one-point limit domain). -/
def pointRealizationShrink :
    Realization (fun _ : Option ℕ => pointPair) pointCorrespondence univ 0 pointLimit (fun _ => 0)
      basePoint (fun _ => basePoint) :=
  pointRealization.shrink (-1 / 4) (1 / 4) (by change (-1 / 2 : ℝ) ≤ -1 / 4; norm_num)
    (by change (1 / 4 : ℝ) ≤ 1 / 2; norm_num)
    (by change (0 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (1 / 4); norm_num) pointRealization.space
    pointRealization.isOpen_space subset_rfl pointRealization.center_mem_space

/-- **The window of `pointRealizationShrink` is `(-1/4, 1/4)`**, strictly shorter than the window
`(-1/2, 1/2)` of `pointRealization`. -/
theorem pointRealizationShrink_lo_hi :
    pointRealizationShrink.lo = -1 / 4 ∧ pointRealizationShrink.hi = 1 / 4 ∧
      pointRealizationShrink.hi - pointRealizationShrink.lo <
        pointRealization.hi - pointRealization.lo := by
  refine ⟨Realization.shrink_lo pointRealization, Realization.shrink_hi pointRealization, ?_⟩
  change (1 / 4 : ℝ) - -1 / 4 < 1 / 2 - -1 / 2
  norm_num

/-- **The good times of `pointRealizationShrink`** are good times of `pointRealization` in the
window `(-1/4, 1/4)`: it has a countable dense set of them, and it is nonempty. -/
theorem pointRealizationShrink_exists_isGoodTime :
    ∃ Q : Set ℝ, Q.Countable ∧
      (∀ w ∈ Q, w ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ∧ pointRealization.IsGoodTime w) ∧
      Ioo (-1 / 4 : ℝ) (1 / 4) ⊆ closure Q ∧ Q.Nonempty := by
  obtain ⟨Q, hQc, hQ, hdense⟩ := pointRealizationShrink.exists_countable_dense_isGoodTime
  refine ⟨Q, hQc, fun w hw => (Realization.isGoodTime_shrink_iff pointRealization).1 (hQ w hw),
    hdense, ?_⟩
  by_contra hQe
  rw [not_nonempty_iff_eq_empty] at hQe
  have h0 := hdense (show (0 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (1 / 4) by norm_num)
  rw [hQe, closure_empty] at h0
  exact h0

/-- The slice maps of `pointRealizationShrink` are those of `pointRealization`
(`Realization.shrink_slice`). -/
theorem pointRealizationShrink_slice (k : ℕ) {w : ℝ} (hw : w ∈ Ioo (-1 / 4 : ℝ) (1 / 4))
    (p : pointLimit.domain) :
    pointRealizationShrink.slice k hw p =
      pointRealization.slice k (Ioo_subset_Ioo (show (-1 / 2 : ℝ) ≤ -1 / 4 by norm_num)
        (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num) hw) p :=
  pointRealization.shrink_slice k hw p

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
