/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.IntervalNeighborhood
import Mathlib.Data.Finset.Max

/-!
# A common closed restriction for finitely many admitted time points

The upper endpoint is the maximum of the actual finite set of times and
one distinguished admitted time. It stays inside the original interval,
even when that interval has an excluded upper endpoint. No topology,
metric, flow, or compactness assumption is used.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Bamler.Transport.TimePoint

/-- Every finite family above an admitted lower face lies in one admitted
nondegenerate closed slab. The distinguished point keeps the construction
nonempty when the finite family is empty. -/
theorem exists_common_closed_slab {M : Type*} {J : Set ℝ}
    (hJ : OrdConnected J) (p₀ : TimePoint M J) {L : ℝ}
    (hL : L ∈ J) (hLp₀ : L < p₀.2.1) (F : Finset (TimePoint M J))
    (hF : ∀ p ∈ F, L ≤ p.2.1) :
    ∃ B : ℝ, L < B ∧ Icc L B ⊆ J ∧ p₀.2.1 ∈ Icc L B ∧
      ∀ p ∈ F, p.2.1 ∈ Icc L B := by
  classical
  let T := insert p₀.2.1 (F.image (fun p => p.2.1))
  have hT : T.Nonempty := ⟨p₀.2.1, Finset.mem_insert_self _ _⟩
  let B := T.max' hT
  have hp₀B : p₀.2.1 ≤ B :=
    T.le_max' _ (Finset.mem_insert_self _ _)
  have hBJ : B ∈ J := by
    have hB : B ∈ T := T.max'_mem hT
    rcases Finset.mem_insert.mp hB with h | h
    · exact h.symm ▸ p₀.2.2
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
      exact hp ▸ p.2.2
  refine ⟨B, hLp₀.trans_le hp₀B, hJ.out hL hBJ, ⟨hLp₀.le, hp₀B⟩, ?_⟩
  intro p hp
  exact ⟨hF p hp, T.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨p, hp, rfl⟩))⟩

end RicciFlow.Bamler.Transport.TimePoint
