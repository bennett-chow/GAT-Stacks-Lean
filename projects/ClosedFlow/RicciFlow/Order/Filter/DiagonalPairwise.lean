/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Order.Filter.AtTopBot.Finite
/-! # A diagonal preserving countably many pairwise subsequence properties -/
open Set Filter
namespace Filter
/-- If every subsequence has a further subsequence satisfying each prescribed
pairwise relation, one strict diagonal satisfies the k-th relation on its k-th tail. -/
theorem exists_strictMono_diagonal_pairwise
    (R : ℕ → ℕ → ℕ → Prop)
    (hR : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧ ∀ i j, R k (φ (ψ i)) (φ (ψ j))) :
    ∃ δ : ℕ → ℕ, StrictMono δ ∧ ∀ k i, k ≤ i → ∀ j, k ≤ j → R k (δ i) (δ j) := by
  classical
  let S := {φ : ℕ → ℕ // StrictMono φ}
  have hh (k : ℕ) (s : S) : ∃ t : S, ∀ i j, R k (s.1 (t.1 i)) (s.1 (t.1 j)) := by
    obtain ⟨ψ, hψ, h⟩ := hR k s.1 s.2
    exact ⟨⟨ψ, hψ⟩, h⟩
  choose next hnext using hh
  let seq : ℕ → S := Nat.rec ⟨id, strictMono_id⟩
    (fun n s => ⟨s.1 ∘ (next n s).1, s.2.comp (next n s).2⟩)
  have hstep (n : ℕ) (i : ℕ) : (seq (n+1)).1 i = (seq n).1 ((next n (seq n)).1 i) := rfl
  have hrange (n : ℕ) : range (seq (n+1)).1 ⊆ range (seq n).1 := by
    rintro _ ⟨i, rfl⟩
    exact ⟨(next n (seq n)).1 i, rfl⟩
  have hranges {n m : ℕ} (hnm : n ≤ m) : range (seq m).1 ⊆ range (seq n).1 := by
    induction m, hnm using Nat.le_induction with
    | base => exact subset_rfl
    | succ m hnm ih => exact (hrange m).trans ih
  let δ (n : ℕ) := (seq (n+1)).1 n
  have hδ : StrictMono δ := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact ((seq (n+1)).2 (Nat.lt_succ_self n)).trans_le
      ((seq (n+1)).2.monotone ((next (n+1) (seq (n+1))).2.id_le (n+1)))
  refine ⟨δ, hδ, ?_⟩
  intro k i hki j hkj
  obtain ⟨i', hi⟩ := hranges (Nat.add_le_add_right hki 1) (mem_range_self i)
  obtain ⟨j', hj⟩ := hranges (Nat.add_le_add_right hkj 1) (mem_range_self j)
  change R k ((seq (i+1)).1 i) ((seq (j+1)).1 j)
  rw [← hi, ← hj, hstep, hstep]
  exact hnext k (seq k) i' j'
end Filter
