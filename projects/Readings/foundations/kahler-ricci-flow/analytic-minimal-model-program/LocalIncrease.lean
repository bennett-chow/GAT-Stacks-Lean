/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.MeasureTheory.Measure.LocalMass
import RicciFlow.MeasureTheory.Measure.SeparatingPotentials

/-! # From local increases to separation by admissible potentials -/

open Set

namespace MeasureTheory.IsLocalFixedMass

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {f : X → ℝ}

/-- To separate a compact set from the complement of G, it suffices
to increase one fixed reference at any given point of G while
leaving it unchanged off G. -/
theorem separates_of_increases (h : IsLocalFixedMass P m) (hf : f ∈ P)
    (inc : ∀ G, IsOpen G → ∀ x ∈ G, ∃ a ∈ P, f x < a x ∧ EqOn a f Gᶜ) :
    HasSeparatingPotentials P := by
  intro K G hk hg sub
  have local_gap : ∃ a ∈ P, EqOn a f Gᶜ ∧ ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, f x + r ≤ a x := by
    refine hk.induction_on ⟨f, hf, fun _ _ => rfl, 1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro V W vw ⟨a, ha, eq, r, hr, gap⟩
      exact ⟨a, ha, eq, r, hr, fun x hx => gap x (vw hx)⟩
    · rintro V W ⟨a, ha, ea, r, hr, ga⟩ ⟨b, hb, eb, s, hs, gb⟩
      refine ⟨_, h.maximum a ha b hb, ?_, min r s, lt_min hr hs, ?_⟩
      · intro x hx
        simp [ea hx, eb hx]
      · rintro x (hx | hx)
        · exact le_max_of_le_left ((add_le_add_right (min_le_left _ _) _).trans (ga x hx))
        · exact le_max_of_le_right ((add_le_add_right (min_le_right _ _) _).trans (gb x hx))
    · intro x hx
      obtain ⟨a, ha, lt, eq⟩ := inc G hg x (sub hx)
      let r := (a x - f x) / 2
      have hr : 0 < r := by unfold r; linarith
      have near : IsOpen {z | f z + r < a z} :=
        isOpen_lt ((h.continuous f hf).add continuous_const) (h.continuous a ha)
      have here : f x + r < a x := by unfold r; linarith
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (near.mem_nhds here), a, ha, eq, r, hr,
        fun _ hz => le_of_lt hz⟩
  obtain ⟨a, ha, eq, r, hr, gap⟩ := local_gap
  refine ⟨a, ha, _, (h.translate f hf (r / 2)).1, r / 2, half_pos hr, ?_, ?_⟩
  · intro x hx
    linarith [gap x hx]
  · intro x hx
    exact (congrArg (· + r / 2) (eq hx)).le

end MeasureTheory.IsLocalFixedMass
