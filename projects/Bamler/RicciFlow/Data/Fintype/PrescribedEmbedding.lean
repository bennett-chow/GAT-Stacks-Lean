/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Data.Fintype.EquivFin

/-! # Finite embeddings with one prescribed image -/

set_option autoImplicit false

namespace Function.Embedding

/-- A cardinality bound permits an embedding that sends a specified source
point to a specified target point. -/
theorem exists_apply_eq_of_card_le {α β : Type*} [Fintype α] [Fintype β]
    (h : Fintype.card α ≤ Fintype.card β) (a : α) (b : β) :
    ∃ e : α ↪ β, e a = b := by
  classical
  obtain ⟨e⟩ := nonempty_of_card_le h
  refine ⟨e.trans (Equiv.swap (e a) b).toEmbedding, ?_⟩
  simp

end Function.Embedding
