/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ClockSubsolution
import RicciFlow.Analysis.Elliptic.StaticCeiling
import RicciFlow.Analysis.Elliptic.RiseBudget

/-! # Comparing a whole trajectory in two different classes

A fixed affine interpolation and a static ceiling work for the
entire trajectory. The mass comparison for the ceiling uses a
possibly larger class than the equation for that time step.
-/

open Set Filter Real
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  {A W v u : X → ℝ} {a M t C D : ℝ} {n : ℕ}

/-- The geometric data at the nodes. The comparison inequalities
here concern measures, before comparing any of the potentials. -/
def HasBarrierPath (μ : Measure X) (n : ℕ) (a M D t : ℝ) (A W v u : X → ℝ) : Prop :=
  ∃ (N : ℕ) (V : ℕ → X → ℝ) (τ : ℕ → ℝ),
    V 0 = v ∧ V N = u ∧ τ 0 = 0 ∧ τ N = t ∧
    (∀ j ≤ N, Measurable (V j) ∧ Integrable (V j) μ) ∧
    ∀ j < N, 0 ≤ τ j ∧ τ j < τ (j + 1) ∧
      ∃ P m Q l, IsLocalFixedMass P m ∧ IsLocalFixedMass Q l ∧
        SolvesExponentialStep P m μ (τ (j + 1) - τ j) (V j) (V (j + 1)) ∧
        (m (V (j + 1))).real univ ≤ M ∧
        (fun x => v x + τ (j + 1) * A x) ∈ P ∧
        μ.withDensity (fun _ => ENNReal.ofReal (a * τ (j + 1) ^ n)) ≤
          m (fun x => v x + τ (j + 1) * A x) ∧
        V (j + 1) ∈ Q ∧ m (V (j + 1)) ≤ l (V (j + 1)) ∧ W ∈ Q ∧
        l W ≤ μ.withDensity (fun _ => ENNReal.ofReal (exp (D / 2)))

/-- The elapsed time is the sum of the individual increments,
even on a nonuniform grid. -/
theorem HasBarrierPath.timed (path : HasBarrierPath μ n a M D t A W v u) :
    HasTimedPath μ M t v u := by
  obtain ⟨N, V, τ, init, last, start, stop, int, data⟩ := path
  refine ⟨N, V, fun j => τ (j + 1) - τ j, init, last, ?_, fun j hj => (int j hj).2, ?_⟩
  · rw [Finset.sum_range_sub, start, stop, sub_zero]
  intro j hj
  obtain ⟨_, inc, P, m, Q, l, hm, _, sol, vol, _⟩ := data j hj
  exact ⟨sub_pos.mpr inc, P, m, sol, hm.finite _ sol.1, vol⟩

/-- At each node compare separately in the moving and the larger
classes. The two bounds have no dependence on the mesh size. -/
theorem HasBarrierPath.sandwich [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]
    (path : HasBarrierPath μ n a M D t A W v u) (ha : 0 < a)
    (ma : Measurable A) (cost : ∀ x, A x ≤ C + 2 * log a) (base : ∀ x, v x ≤ W x) :
    Measurable u ∧ (∀ x, v x + t * A x + lowerClock n C t ≤ u x) ∧
      ∀ x, u x ≤ W x + D * t := by
  obtain ⟨N, V, τ, init, last, start, stop, int, data⟩ := path
  have mv : Measurable v := init ▸ (int 0 (Nat.zero_le _)).1
  have cmp (j : ℕ) (hj : j ≤ N) :
      (∀ x, v x + τ j * A x + lowerClock n C (τ j) ≤ V j x) ∧
      ∀ x, V j x ≤ W x + D * τ j := by
    induction j with
    | zero => simpa [start, init, lowerClock_zero] using base
    | succ j ih =>
      obtain ⟨lo, hi⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨pos, inc, P, m, Q, l, hm, hl, sol, _, adm, mass, big, dom, hw, top⟩ := data j hj
      exact ⟨sol.lower_clock hm pos inc ha mv ma cost adm mass lo,
        sol.static_ceiling hl inc (int j (Nat.le_of_succ_le hj)).1 big dom hw top hi⟩
  rw [← last, ← stop]
  exact ⟨(int N le_rfl).1, cmp N le_rfl⟩

end MeasureTheory
