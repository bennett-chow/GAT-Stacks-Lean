/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Topology.Sequences.DiagonalSubsequence
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Gluing local subsequential limits on an increasing exhaustion -/

open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open Set Filter
open scoped Topology

namespace RicciFlow.VolumeDichotomy

/-- Extract one subsequence on a countable exhaustion. Each local limit retains its
property and is the restriction of the global limit, by uniqueness on overlaps. -/
theorem exists_uniform_limit_on_exhaustion
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] [Nonempty Y]
    (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n)) (hmono : Monotone U)
    (f : ℕ → X → Y) (P : ℕ → (X → Y) → Prop)
    (hlocal : ∀ n (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ v : X → Y, P n v ∧
        ∀ C : Set X, IsCompact C → C ⊆ U n →
          TendstoUniformlyOn (fun i => f (σ (τ i))) v atTop C) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ v : X → Y,
      (∀ n, ∃ w : X → Y, P n w ∧ EqOn v w (U n)) ∧
      ∀ C : Set X, IsCompact C → C ⊆ ⋃ n, U n →
        TendstoUniformlyOn (fun i => f (τ i)) v atTop C := by
  classical
  let T := {σ : ℕ → ℕ // StrictMono σ}
  choose r hr w hw hconv using fun n (s : T) => hlocal n s.val s.property
  let step (n : ℕ) (s : T) : T := ⟨s.val ∘ r n s, s.property.comp (hr n s)⟩
  let q : ℕ → T := Nat.rec ⟨id, strictMono_id⟩ step
  obtain ⟨τ, hτ, htail⟩ :=
    exists_strictMono_diagonal_of_nested_ranges
      (fun n => (q n).val) (fun n => (q n).property)
      (fun n _ ⟨i, hi⟩ => ⟨r n (q n) i, hi⟩)
  let v := fun n => w n (q n)
  have hc (n : ℕ) (C : Set X) (hC : IsCompact C) (hCU : C ⊆ U n) :
      TendstoUniformlyOn (fun i => f (τ i)) (v n) atTop C := by
    obtain ⟨a, ha, he⟩ := htail (n + 1)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h := ha.tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.mp (hconv n (q n) C hC hCU) ε hε)
    obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp h
    apply eventually_atTop.mpr
    refine ⟨n + 1 + i₀, fun i hi x hx => ?_⟩
    have he' := he (i - (n+1))
    rw [Nat.add_sub_of_le (by omega : n+1 ≤ i)] at he'
    rw [he']
    exact hi₀ (i - (n+1)) (by omega) x hx
  have hpoint (n : ℕ) (x : X) (hx : x ∈ U n) :
      Tendsto (fun i => f (τ i) x) atTop (𝓝 (v n x)) :=
    (hc n {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at (mem_singleton x)
  let g (x : X) := if h : ∃ n, x ∈ U n then v h.choose x else Classical.choice ‹Nonempty Y›
  have heq (n : ℕ) : EqOn g (v n) (U n) := by
    intro x hx
    have h : ∃ m, x ∈ U m := ⟨n, hx⟩
    simpa [g, h] using tendsto_nhds_unique (hpoint h.choose x h.choose_spec) (hpoint n x hx)
  refine ⟨τ, hτ, g, fun n => ⟨v n, hw n (q n), heq n⟩, ?_⟩
  intro C hC hCU
  obtain ⟨n, hn⟩ := hC.elim_directed_cover U hU hCU hmono.directed_le
  exact (hc n C hC hn).congr_right ((heq n).symm.mono hn)

end RicciFlow.VolumeDichotomy
