/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Topology.Sequences.DiagonalSubsequence
import Mathlib.Topology.Bases

/-! # Stabilizing an open convergence locus on one common subsequence

A second-countable basis lets us retain each neighborhood which can still be
made regular. This selects one sequence on which the open locus is unchanged
under every further extraction.
-/
open Set Function TopologicalSpace
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
namespace RicciFlow.VolumeDichotomy

/-- An open locus increasing under subsequences and insensitive to a finite
initial segment is stable along one subsequence, simultaneously at every point. -/
theorem exists_strictMono_with_stable_open_locus {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (U : (ℕ → ℕ) → Set X)
    (openU : ∀ σ, StrictMono σ → IsOpen (U σ))
    (extract : ∀ σ κ, StrictMono σ → StrictMono κ → U σ ⊆ U (σ ∘ κ))
    (tail : ∀ σ, StrictMono σ → ∀ n : ℕ, U (fun i => σ (n + i)) ⊆ U σ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ κ : ℕ → ℕ, StrictMono κ → U (σ ∘ κ) = U σ := by
  classical
  obtain ⟨B, base⟩ := exists_seq_basis X
  let T := {σ : ℕ → ℕ // StrictMono σ}
  have select (n : ℕ) (s : T) : ∃ κ : T,
      (∃ ν : T, B n ⊆ U (s.val ∘ ν.val)) → B n ⊆ U (s.val ∘ κ.val) := by
    by_cases yes : ∃ ν : T, B n ⊆ U (s.val ∘ ν.val)
    · obtain ⟨ν, hit⟩ := yes
      exact ⟨ν, fun _ => hit⟩
    · exact ⟨⟨id, strictMono_id⟩, fun h => (yes h).elim⟩
  choose nextRow chosen using select
  let step (n : ℕ) (s : T) : T :=
    ⟨s.val ∘ (nextRow n s).val, s.property.comp (nextRow n s).property⟩
  let q : ℕ → T := Nat.rec ⟨id, strictMono_id⟩ step
  obtain ⟨σ, hσ, diag⟩ := exists_strictMono_diagonal_of_nested_ranges
    (fun n => (q n).val) (fun n => (q n).property)
    (fun n _ ⟨i, hi⟩ => ⟨(nextRow n (q n)).val i, hi⟩)
  have persists (n : ℕ) : U (q n).val ⊆ U σ := by
    obtain ⟨a, ha, eq⟩ := diag n
    have same : (q n).val ∘ a = fun i => σ (n + i) := funext fun i => (eq i).symm
    exact (extract _ _ (q n).property ha).trans (same.symm ▸ tail σ hσ n)
  refine ⟨σ, hσ, fun κ hκ => le_antisymm ?_ (extract σ κ hσ hκ)⟩
  intro x hx
  obtain ⟨b, ⟨n, rfl⟩, xb, inside⟩ := base.exists_subset_of_mem_open hx (openU _ (hσ.comp hκ))
  apply persists (n + 1)
  refine chosen n (q n) ?_ xb
  obtain ⟨a, ha, eq⟩ := diag n
  let j (i : ℕ) := κ (n + i) - n
  have add (i : ℕ) : n + j i = κ (n + i) :=
    Nat.add_sub_of_le ((Nat.le_add_right _ _).trans (hκ.le_apply : n + i ≤ κ (n + i)))
  have hj : StrictMono j := by
    intro i k hik
    have h := hκ (Nat.add_lt_add_left hik n)
    rw [← add i, ← add k] at h
    omega
  refine ⟨⟨a ∘ j, ha.comp hj⟩, ?_⟩
  have same : (q n).val ∘ (a ∘ j) = (σ ∘ κ) ∘ (n + ·) := by
    funext i
    exact (eq (j i)).symm.trans (congrArg σ (add i))
  rw [same]
  exact inside.trans (extract _ _ (hσ.comp hκ) fun _ _ hi => Nat.add_lt_add_left hi n)

end RicciFlow.VolumeDichotomy
