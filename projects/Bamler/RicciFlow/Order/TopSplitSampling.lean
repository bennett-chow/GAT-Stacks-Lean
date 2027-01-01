/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Order.FiniteForwardSelection
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
/-! # Join a lower finite sampler to a greatest time -/
open Set Filter TopologicalSpace
open scoped Topology
/-- Join the least-future selector on a lower compact part to a greatest point.
The new selector agrees EXACTLY on the lower part and is constant at the greatest
point above the cutoff. It is monotone, future-directed and fixes all samples. -/
theorem Finset.exists_least_future_with_top {I : Set ℝ} {K : Set I}
    (T : I) (hT : T ∈ K) (hmax : ∀ t ∈ K, t ≤ T)
    {c : ℝ} (hc : c < T) (S : Finset I)
    (hS : ∀ s ∈ S, s ∈ K ∧ (s : ℝ) ≤ c)
    (σ : {t : I | t ∈ K ∧ (t : ℝ) ≤ c} → (S : Set I))
    (hge : ∀ t : {t : I | t ∈ K ∧ (t : ℝ) ≤ c}, (t : I) ≤ (σ t : I))
    (hmin : ∀ (t : {t : I | t ∈ K ∧ (t : ℝ) ≤ c}) (s : (S : Set I)),
      (t : I) ≤ (s : I) → (σ t : I) ≤ s) :
    ∃ U : Finset I, (∀ t ∈ U, t ∈ K) ∧ T ∈ U ∧
      ∃ τ : K → (U : Set I), Monotone τ ∧
        (∀ t : K, (t : I) ≤ (τ t : I)) ∧
        (∀ t : K, (t : I) ∈ U → (τ t : I) = t) ∧
        (∀ (t : K) (ht : ((t : I) : ℝ) ≤ c),
          (τ t : I) = σ ⟨t,t.2,ht⟩) ∧
        (∀ (t : K), c < ((t : I) : ℝ) → (τ t : I) = T) := by
  classical
  let U := insert T S
  have hcover : ∀ t ∈ K, ∃ s ∈ (U : Set I), t ≤ s := by
    intro t ht
    exact ⟨T,Finset.mem_insert_self _ _,hmax t ht⟩
  obtain ⟨τ,hτ,hτge,hτmin,hτfix⟩ := U.finite_toSet.exists_monotone_least_future hcover
  refine ⟨U,?_,Finset.mem_insert_self _ _,τ,hτ,hτge,hτfix,?_,?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hT
    · exact (hS t ht).1
  · intro t ht
    let s := σ ⟨t,t.2,ht⟩
    have hsS : (s : I) ∈ S := s.2
    have hsU : (s : I) ∈ U := Finset.mem_insert_of_mem hsS
    have hup : (τ t : I) ≤ s := hτmin t ⟨s,hsU⟩ (hge ⟨t,t.2,ht⟩)
    have hτS : (τ t : I) ∈ S := by
      rcases Finset.mem_insert.mp (τ t).2 with he | hs
      · have hsle := (hS s hsS).2
        have hval : ((τ t : I) : ℝ) ≤ (s : I) := hup
        rw [he] at hval
        linarith
      · exact hs
    exact le_antisymm hup (hmin ⟨t,t.2,ht⟩ ⟨τ t,hτS⟩ (hτge t))
  · intro t ht
    rcases Finset.mem_insert.mp (τ t).2 with he | hs
    · exact he
    · have hsle := (hS (τ t) hs).2
      have hlow : ((t : I) : ℝ) ≤ ((τ t : I) : ℝ) := hτge t
      linarith
