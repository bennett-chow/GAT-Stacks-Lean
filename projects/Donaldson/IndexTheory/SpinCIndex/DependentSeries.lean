import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Uniform summation estimates for a family of distinct Banach spaces

The values in distinct fibers need not be added or compared to each other.
Only the real norms of their tails share a common summable majorant.
-/

noncomputable section

open Filter
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {ι X : Type*} {F : X → Type*}
  [∀ x, NormedAddCommGroup (F x)] [∀ x, CompleteSpace (F x)]

/-- A scalar summable majorant controls all tails of a dependent Banach-valued
series with one finite set, without identifying its distinct value spaces. -/
theorem uniform_tails_dependentSeries (f : ι → ∀ x, F x) {u : ι → ℝ}
    (hu : Summable u) (hf : ∀ j x, ‖f j x‖ ≤ u j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : Finset ι in atTop, ∀ x, ‖(∑' j, f j x) - ∑ j ∈ a, f j x‖ < ε := by
  filter_upwards [(tendsto_order.1 (tendsto_tsum_compl_atTop_zero u)).2 _ hε] with a ha x
  have hn : Summable (fun j => ‖f j x‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => hf j x) hu
  rw [← hn.of_norm.sum_add_tsum_subtype_compl a, add_sub_cancel_left]
  exact ((norm_tsum_le_tsum_norm (hn.subtype _)).trans
    ((hn.subtype _).tsum_le_tsum (fun j => hf j x) (hu.subtype _))).trans_lt ha

end IndexTheory.SpinCIndex
