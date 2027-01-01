/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.PositiveRise

/-! # A budget uniform in the partition

Only the sum of the time increments occurs in the bound. The
comparison classes and the mass operators may vary at each step.
-/

open Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {t M : ℝ} {v u : X → ℝ}

/-- A trajectory of exponential equations with total time t and
a common mass ceiling M. Record it for one fixed initial datum. -/
def HasTimedPath (μ : Measure X) (M t : ℝ) (v u : X → ℝ) : Prop :=
  ∃ (N : ℕ) (V : ℕ → X → ℝ) (h : ℕ → ℝ),
    V 0 = v ∧ V N = u ∧ ∑ j ∈ Finset.range N, h j = t ∧
    (∀ j ≤ N, Integrable (V j) μ) ∧
    ∀ j < N, 0 < h j ∧ ∃ P m, SolvesExponentialStep P m μ (h j) (V j) (V (j + 1)) ∧
      m (V (j + 1)) univ ≠ ∞ ∧ (m (V (j + 1))).real univ ≤ M

/-- The positive part of a net increase is bounded by the sum
of the positive parts of the increments. -/
theorem HasTimedPath.rise (path : HasTimedPath μ M t v u) :
    (∫ x, max (u x - v x) 0 ∂μ) ≤ 2 * t * M := by
  obtain ⟨N, V, h, start, last, time, int, step⟩ := path
  have iv : Integrable v μ := start ▸ int 0 (Nat.zero_le _)
  have bound (j : ℕ) (hj : j ≤ N) :
      (∫ x, max (V j x - v x) 0 ∂μ) ≤ 2 * (∑ i ∈ Finset.range j, h i) * M := by
    induction j with
    | zero => simp [start]
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      have prev := ih hj'
      obtain ⟨hp, P, m, sol, fin, vol⟩ := step j hj
      have next := (sol.rise hp (int j hj') (int _ hj) fin).trans
        (mul_le_mul_of_nonneg_left vol (by positivity))
      have h₁ : Integrable (fun x => max (V j x - v x) 0) μ := ((int j hj').sub iv).pos_part
      have h₂ : Integrable (fun x => max (V (j + 1) x - V j x) 0) μ :=
        ((int _ hj).sub (int j hj')).pos_part
      apply le_trans (b := ∫ x, max (V j x - v x) 0 + max (V (j + 1) x - V j x) 0 ∂μ)
      · apply integral_mono ((int _ hj).sub iv).pos_part (h₁.add h₂)
        intro x
        change max (V (j + 1) x - v x) 0 ≤
          max (V j x - v x) 0 + max (V (j + 1) x - V j x) 0
        refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
        linarith [le_max_left (V j x - v x) 0, le_max_left (V (j + 1) x - V j x) 0]
      rw [integral_add h₁ h₂, Finset.sum_range_succ]
      linarith
  rw [← last, ← time]
  exact bound N le_rfl

/-- In particular the mass of any fixed positive excursion tends
to zero as the total time tends to zero. -/
theorem HasTimedPath.excursion (path : HasTimedPath μ M t v u) (d : ℝ) :
    d * μ.real {x | d ≤ max (u x - v x) 0} ≤ 2 * t * M := by
  have rise := path.rise
  obtain ⟨N, V, h, rfl, rfl, _, int, _⟩ := path
  exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => le_max_right _ _)
    ((int N le_rfl).sub (int 0 (Nat.zero_le _))).pos_part d).trans rise

end MeasureTheory
