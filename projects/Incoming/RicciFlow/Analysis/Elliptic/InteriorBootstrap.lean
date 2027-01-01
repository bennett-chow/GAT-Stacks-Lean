/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LocalSmoothBound

/-! # Iterating interior estimates with a loss of domain -/

open Set

namespace Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Set E} {w : ℕ → E → ℝ}

/-- Two local PDE inputs. First obtain two derivatives on compact
subsets. Each further estimate can use the preceding bound on a larger
compact set. There is no assertion up to the boundary of Ω. -/
def HasInteriorGain (Ω : Set E) (w : ℕ → E → ℝ) : Prop :=
  (∀ K, IsCompact K → K ⊆ Ω → BoundsThrough K 1 w) ∧
  ∀ n K, IsCompact K → K ⊆ Ω → BoundsThrough K (n + 1) w →
    ∀ L, IsCompact L → L ⊆ interior K → BoundsThrough L (n + 2) w

/-- At a given finite order we need only finitely many intermediate
sets. We do not take an infinite intersection of shrinking domains. -/
theorem HasInteriorGain.bounds [LocallyCompactSpace E] (gain : HasInteriorGain Ω w)
    (op : IsOpen Ω) (n : ℕ) {L : Set E} (compact : IsCompact L) (sub : L ⊆ Ω) :
    BoundsThrough L n w := by
  have step (k : ℕ) : ∀ K, IsCompact K → K ⊆ Ω → BoundsThrough K (k + 1) w := by
    induction k with
    | zero => exact gain.1
    | succ k ih =>
      intro K hK hsub
      obtain ⟨T, hT, room, inside⟩ := exists_compact_between hK op hsub
      exact gain.2 k T hT inside (ih T hT inside) K hK room
  cases n with
  | zero => exact (gain.1 L compact sub).first
  | succ n => exact step n L compact sub

end Real
