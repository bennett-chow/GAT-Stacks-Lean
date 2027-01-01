import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Comparisons

/-! Mark a prescribed point exactly while preserving a fixed sequence of comparisons. -/
noncomputable section
open Metric Set Filter
open scoped Topology
namespace Metric.ExpandingPointedComparisons
variable {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)]
  {Y : Type*} [PseudoMetricSpace Y] {p : ∀ i, X i} {b : Y}

/-- A comparison can send a lift of any prescribed target point exactly to that point.
It still has vanishing uniform perturbation and distortion on the original expanding
balls, which eventually contain every fixed closed ball about the new marked points. -/
theorem exists_exact_rebased_maps (C : ExpandingPointedComparisons p b) (y : Y) :
    ∃ (t : ∀ i, X i) (F : ∀ i, X i → Y), (∀ i, F i (t i) = y) ∧
      (∀ D : ℝ, ∀ᶠ i in atTop, closedBall (t i) D ⊆ ball (p i) (C.radius i)) ∧
      (∀ ε > 0, ∀ᶠ i in atTop, ∀ x, dist (F i x) (C.map i x) < ε) ∧
      ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ ball (p i) (C.radius i), ∀ z ∈ ball (p i) (C.radius i),
        |dist (F i x) (F i z) - dist x z| ≤ ε := by
  classical
  obtain ⟨t, hb, he, _⟩ := C.exists_recentered_lifts y
  let F (i : ℕ) (x : X i) := if x = t i then y else C.map i x
  have hd : ∀ᶠ i in atTop, ∀ x, dist (F i x) (C.map i x) ≤ C.error i := by
    filter_upwards [he] with i hi x
    by_cases hx : x = t i
    · subst x
      simpa [F, dist_comm] using hi
    · simpa [F, hx] using (C.error_pos i).le
  refine ⟨t, F, fun i => by simp [F], fun D => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [hb, C.radius_top.eventually_gt_atTop (D + dist y b + 2)] with i hi hR x hx
    change dist x (p i) < _
    linarith [dist_triangle x (t i) (p i), mem_closedBall.mp hx]
  · filter_upwards [hd, C.error_zero.eventually_lt_const hε] with i hi hδ x using (hi x).trans_lt hδ
  · filter_upwards [hd, C.error_zero.eventually_lt_const (show 0 < ε / 3 by positivity)]
      with i hi hε x hx z hz
    have H := dist_dist_dist_le (F i x) (F i z) (C.map i x) (C.map i z)
    rw [Real.dist_eq] at H
    obtain ⟨ha, hb⟩ := abs_le.mp H
    obtain ⟨hc, hd⟩ := abs_le.mp (C.distortion i x hx z hz)
    apply abs_le.mpr
    constructor <;> linarith [hi x, hi z]

end Metric.ExpandingPointedComparisons
