/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Data.Set.Finite.Lemmas
/-! # One monotone least-future selector on a finite ordered set -/
universe u v w
open Set
namespace Set
/-- A finite time set with a future sample for every original time has a
single monotone least-future selector. Every sampled original time is fixed. -/
theorem Finite.exists_monotone_least_future {α : Type*} [LinearOrder α] {A S : Set α}
    (hS : S.Finite)
    (hcover : ∀ t ∈ A, ∃ s ∈ S, t ≤ s) :
    ∃ τ : A → S, Monotone τ ∧ (∀ t : A, (t : α) ≤ τ t) ∧
      (∀ (t : A) (s : S), (t : α) ≤ (s : α) → (τ t : α) ≤ s) ∧
      ∀ t : A, (t : α) ∈ S → (τ t : α) = t := by
  classical
  have hex (t : A) : ∃ s ∈ S ∩ Ici (t : α), ∀ r ∈ S ∩ Ici (t : α), s ≤ r := by
    obtain ⟨s, hs, hts⟩ := hcover t t.2
    exact Set.exists_min_image (S ∩ Ici (t : α)) id
      (hS.inter_of_left _) ⟨s, hs, hts⟩
  choose f hf hmin using hex
  let τ (t : A) : S := ⟨f t, (hf t).1⟩
  refine ⟨τ, ?_, fun t => (hf t).2, ?_, ?_⟩
  · intro s t hst
    exact hmin s (f t) ⟨(hf t).1, (show (s : α) ≤ (t : α) from hst).trans (hf t).2⟩
  · intro t s hts
    exact hmin t s ⟨s.2, hts⟩
  · intro t ht
    exact le_antisymm (hmin t t ⟨ht, le_rfl⟩) (hf t).2
end Set
