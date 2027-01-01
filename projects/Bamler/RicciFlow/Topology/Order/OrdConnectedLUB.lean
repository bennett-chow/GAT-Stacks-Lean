/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.Bounds.Basic

/-!
# Order-connected sets below their least upper bound

An order-connected set containing `t` contains every point of `[t, a)` when `a` is its least
upper bound.
-/

open Set

namespace Set.OrdConnected

variable {α : Type*} [LinearOrder α] {I : Set α}

/-- An order-connected set contains `[t, a)` for each of its points `t`, where `a` is its least
upper bound. -/
theorem Ico_subset_of_isLUB (hI : I.OrdConnected) {a t : α} (ha : IsLUB I a) (ht : t ∈ I) :
    Ico t a ⊆ I := by
  intro u ⟨htu, hua⟩
  obtain ⟨v, hv, huv, -⟩ := ha.exists_between hua
  exact hI.out ht hv ⟨htu, huv.le⟩

end Set.OrdConnected
