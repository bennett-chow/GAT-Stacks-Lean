/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularClock

/-! # One continuous slice controls the entire strip -/

open Set

namespace MeasureTheory

variable {X Y I : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [TopologicalSpace X]
  {D : I → Real.LeviMean Y} {n : ℕ} {C : RegularMassChart X Y n} {f : X → ℝ}

/-- Restrict a continuous extension. -/
theorem RegularMassChart.HasWeakInput.continuous (data : C.HasWeakInput D f)
    (hi : Continuous C.inclusion) : Continuous f := by
  obtain ⟨g, cg, rfl, _⟩ := data
  exact cg.comp hi

omit [TopologicalSpace X] in
/-- The zero slice extends to the compact model. The parameter slope
then bounds all other values on the closed strip. -/
theorem RegularMassChart.HasWeakInput.strip_bound [CompactSpace Y]
    {v : X → ℝ → ℝ} {L R : ℝ} (input : C.HasWeakInput D (fun x => v x 0))
    (hl : 0 ≤ L) (hr : 0 < R) (lip : ∀ x r s, |v x r - v x s| ≤ L * |r - s|) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x r, |r| ≤ R → |v x r| ≤ B := by
  obtain ⟨g, cg, eq, _⟩ := input
  obtain ⟨B, bound⟩ := isCompact_univ.bddAbove_image cg.abs.continuousOn
  refine ⟨max 0 B + L * R, by positivity, fun x r h => ?_⟩
  have hz : |v x 0| ≤ max 0 B := by
    rw [show v x 0 = g (C.inclusion x) from congrFun eq x]
    exact (bound ⟨C.inclusion x, mem_univ _, rfl⟩).trans (le_max_right _ _)
  have near := lip x r 0
  rw [sub_zero] at near
  have cost := near.trans (mul_le_mul_of_nonneg_left h hl)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp cost).1, (abs_le.mp hz).1],
    by linarith [(abs_le.mp cost).2, (abs_le.mp hz).2]⟩

/-- Restrict the extra data to a single chart without changing the
approximating equations. -/
theorem HasShortSolutions.weaken [MeasurableSpace X] {P : Set (X → ℝ)}
    {m : (X → ℝ) → Measure X} {μ : Measure X} {h : ℝ}
    {R S : ℝ → (X → ℝ) → (X → ℝ) → Prop} (data : HasShortSolutions P m μ h f R)
    (imp : ∀ k a u, R k a u → S k a u) : HasShortSolutions P m μ h f S := by
  intro t ht half
  obtain ⟨a, u, ca, close, sol, geo⟩ := data t ht half
  exact ⟨a, u, ca, close, sol, imp _ _ _ geo⟩

end MeasureTheory
