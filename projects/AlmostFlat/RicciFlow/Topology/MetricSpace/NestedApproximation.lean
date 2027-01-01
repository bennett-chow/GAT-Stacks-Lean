/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! # Uniform approximate stabilization of nested sets in a compact metric space

A finite cover bounds how often an increasing family can add a point separated
from every earlier point. The bound is chosen before the increasing family.
The sets need not be closed, finite, or nonempty.
-/

open Set Metric

/-- An increasing sequence of subsets of a fixed compact set has an early
step at which every new point is close to an old point. The index bound depends
only on the compact set and the requested accuracy. -/
theorem IsCompact.exists_uniform_nested_approximation
    {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ A : ℕ → Set X, Monotone A → (∀ i, A i ⊆ K) →
      ∃ i < N, ∀ x ∈ A (i + 1), ∃ y ∈ A i, dist x y < ε := by
  classical
  obtain ⟨T, _, hT, hcover⟩ := hK.finite_cover_balls (show 0 < ε / 2 by linarith)
  let := hT.fintype
  refine ⟨Fintype.card T + 1, by omega, ?_⟩
  intro A hmono hsub
  by_contra hnone
  push Not at hnone
  choose x hx hfar using fun i : Fin (Fintype.card T + 1) => hnone i.val i.isLt
  have hcenter (i : Fin (Fintype.card T + 1)) : ∃ c : T, dist (x i) c < ε / 2 := by
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcover (hsub _ (hx i)))
    exact ⟨⟨c, hc⟩, hxc⟩
  choose c hc using hcenter
  have hsep (i j : Fin (Fintype.card T + 1)) (hij : i < j) : ε ≤ dist (x j) (x i) :=
    hfar j (x i) (hmono (Nat.succ_le_iff.mpr hij) (hx i))
  have hclose (i j : Fin (Fintype.card T + 1)) (hij : c i = c j) :
      dist (x j) (x i) < ε := by
    have hh := dist_triangle (x j) (c j : X) (x i)
    have hci := hc i
    rw [hij] at hci
    rw [dist_comm (c j : X) (x i)] at hh
    linarith [hc j]
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (not_lt_of_ge (hsep i j hlt)) (hclose i j hij)
    · exact (not_lt_of_ge (hsep j i hgt)) (hclose j i hij.symm)
  have hh := Fintype.card_le_of_injective c hinj
  simp only [Fintype.card_fin] at hh
  omega
