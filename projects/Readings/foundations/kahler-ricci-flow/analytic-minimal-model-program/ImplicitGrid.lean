/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MovingStart

/-! # The actual nodes and the comparison classes -/

open Real Set
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
  {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X} {T : ℝ}
  {N : ℕ} {t : ℕ → ℝ} {u : ℕ → X → ℝ}

/-- An actual implicit trajectory from time zero. Only the new
time determines the mass operator. -/
structure IsImplicitGrid (μ : Measure X) (g : X → ℝ) (T : ℝ) (P : ℝ → Set (X → ℝ))
    (m : ℝ → (X → ℝ) → Measure X) (N : ℕ) (t : ℕ → ℝ) (u : ℕ → X → ℝ) : Prop where
  start : t 0 = 0
  stop : t N ≤ T
  init : u 0 = g
  inc : ∀ j < N, t j < t (j + 1)
  solve : ∀ j < N, SolvesExponentialStep (P (t (j + 1))) (m (t (j + 1))) μ
    (t (j + 1) - t j) (u j) (u (j + 1))

/-- Every new node belongs to the open-left time interval. -/
theorem IsImplicitGrid.time (grid : IsImplicitGrid μ g T P m N t u)
    {j : ℕ} (hj : j < N) : t (j + 1) ∈ Ioc 0 T := by
  have mono := strictMonoOn_Iic_of_lt_succ grid.inc
  exact ⟨grid.start ▸ mono (Nat.zero_le N) hj (Nat.succ_pos _),
    (mono.monotoneOn hj (mem_Iic.mpr le_rfl) hj).trans grid.stop⟩

variable [TopologicalSpace X]

/-- A lower mass law in the moving class and an upper law in
one dominating class. Their constants are independent of the grid. -/
def HasClassBarriers (μ : Measure X) (n : ℕ) (g : X → ℝ) (T : ℝ)
    (P : ℝ → Set (X → ℝ)) (m : ℝ → (X → ℝ) → Measure X) : Prop :=
  ∃ (A W : X → ℝ) (a B D : ℝ) (Q : Set (X → ℝ)) (l : (X → ℝ) → Measure X),
    0 < a ∧ 0 < B ∧ 0 ≤ D ∧ Measurable A ∧ (∀ x, |A x| ≤ B) ∧
    (∀ x, g x ≤ W x) ∧ (∀ x, W x ≤ g x + B) ∧ IsLocalFixedMass Q l ∧ W ∈ Q ∧
    l W ≤ μ.withDensity (fun _ => ENNReal.ofReal (exp (D / 2))) ∧
    ∀ s ∈ Ioc 0 T, (fun x => g x + s * A x) ∈ P s ∧
      μ.withDensity (fun _ => ENNReal.ofReal (a * s ^ n)) ≤ m s (fun x => g x + s * A x) ∧
      ∀ v ∈ P s, v ∈ Q ∧ m s v ≤ l v

end MeasureTheory
