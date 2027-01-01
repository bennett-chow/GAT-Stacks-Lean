/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic.Choose
/-! # Convergence witnessed by sequences from strict sides
An isolated side requires no sequence. Monotone witnesses can always be chosen.
-/
open Set Filter
open scoped Topology
namespace Filter
/-- A countably generated nontrivial filter admits a convergent sequence whose
every term satisfies any given eventual property. -/
theorem exists_seq_tendsto_eventually_prop {X : Type*}
    (l : Filter X) [l.IsCountablyGenerated] [l.NeBot] {p : X → Prop}
    (hp : ∀ᶠ x in l, p x) :
    ∃ u : ℕ → X, (∀ n, p (u n)) ∧ Tendsto u atTop l := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto l
  obtain ⟨N, hN⟩ := (hu.eventually hp).exists_forall_of_atTop
  exact ⟨fun n => u (n + N), fun n => hN _ (Nat.le_add_left N n),
    hu.comp (tendsto_add_atTop_nat N)⟩
end Filter

namespace Filter
/-- Full continuity on a real subset is exactly convergence from both strict sides. -/
theorem continuousAt_iff_tendsto_sides_subtype_real
    {S : Set ℝ} (f : S → ℝ) (t₀ : S) :
    ContinuousAt f t₀ ↔
      Tendsto f (comap (fun t : S => (t : ℝ)) (𝓝[<] (t₀ : ℝ))) (𝓝 (f t₀)) ∧
      Tendsto f (comap (fun t : S => (t : ℝ)) (𝓝[>] (t₀ : ℝ))) (𝓝 (f t₀)) := by
  have hpure : comap (fun t : S => (t : ℝ)) (pure (t₀ : ℝ)) = pure t₀ := by
    rw [comap_pure, ← principal_singleton]
    congr 1
    ext t
    simp only [mem_preimage, mem_singleton_iff]
    exact Subtype.ext_iff.symm
  change Tendsto f (𝓝 t₀) (𝓝 (f t₀)) ↔ _
  rw [nhds_subtype, ← nhdsLE_sup_nhdsGT (t₀ : ℝ), ← Iio_insert,
    nhdsWithin_insert, comap_sup, comap_sup, hpure, tendsto_sup, tendsto_sup]
  have hp : Tendsto f (pure t₀) (𝓝 (f t₀)) := by
    rw [Tendsto, map_pure]
    exact pure_le_nhds _
  simp only [hp, true_and]
end Filter

namespace Filter
/-- One sequence witnesses convergence from the left; an isolated side needs no
sequence. The time domain has its inherited real topology. -/
def HasLeftConvergentSequence {S : Set ℝ} {X : Type*} [TopologicalSpace X]
    (f : S → X) (t₀ : S) (a : X) : Prop :=
  comap (fun t : S => (t : ℝ)) (𝓝[<] (t₀ : ℝ)) = ⊥ ∨
    ∃ u : ℕ → S, (∀ n, u n < t₀) ∧
      Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (t₀ : ℝ)) ∧
      Tendsto (fun n => f (u n)) atTop (𝓝 a)

/-- One sequence witnesses convergence from the right, unless that side is isolated. -/
def HasRightConvergentSequence {S : Set ℝ} {X : Type*} [TopologicalSpace X]
    (f : S → X) (t₀ : S) (a : X) : Prop :=
  comap (fun t : S => (t : ℝ)) (𝓝[>] (t₀ : ℝ)) = ⊥ ∨
    ∃ u : ℕ → S, (∀ n, t₀ < u n) ∧
      Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (t₀ : ℝ)) ∧
      Tendsto (fun n => f (u n)) atTop (𝓝 a)

/-- A full left limit supplies a strict left sequence whenever that side accumulates. -/
theorem Tendsto.hasLeftConvergentSequence {S : Set ℝ} {X : Type*}
    [TopologicalSpace X] {f : S → X} {t₀ : S} {a : X}
    (hf : Tendsto f (comap (fun t : S => (t : ℝ)) (𝓝[<] (t₀ : ℝ))) (𝓝 a)) :
    HasLeftConvergentSequence f t₀ a := by
  let l := comap (fun t : S => (t : ℝ)) (𝓝[<] (t₀ : ℝ))
  by_cases hl : l = ⊥
  · exact Or.inl hl
  · have : l.NeBot := ⟨hl⟩
    obtain ⟨u, hu, hut⟩ := exists_seq_tendsto_eventually_prop l
      (p := fun t : S => t < t₀) (tendsto_comap.eventually self_mem_nhdsWithin)
    exact Or.inr ⟨u, hu, (tendsto_comap.mono_right nhdsWithin_le_nhds).comp hut,
      hf.comp hut⟩

/-- A full right limit supplies a strict right sequence whenever that side accumulates. -/
theorem Tendsto.hasRightConvergentSequence {S : Set ℝ} {X : Type*}
    [TopologicalSpace X] {f : S → X} {t₀ : S} {a : X}
    (hf : Tendsto f (comap (fun t : S => (t : ℝ)) (𝓝[>] (t₀ : ℝ))) (𝓝 a)) :
    HasRightConvergentSequence f t₀ a := by
  let l := comap (fun t : S => (t : ℝ)) (𝓝[>] (t₀ : ℝ))
  by_cases hl : l = ⊥
  · exact Or.inl hl
  · have : l.NeBot := ⟨hl⟩
    obtain ⟨u, hu, hut⟩ := exists_seq_tendsto_eventually_prop l
      (p := fun t : S => t₀ < t) (tendsto_comap.eventually self_mem_nhdsWithin)
    exact Or.inr ⟨u, hu, (tendsto_comap.mono_right nhdsWithin_le_nhds).comp hut,
      hf.comp hut⟩

end Filter

namespace Filter
/-- A sequence approaching a strict upper bound has a strictly increasing subsequence. -/
theorem Tendsto.exists_strictMono_subsequence_of_forall_lt
    {A : Type*} [LinearOrder A] [TopologicalSpace A] [OrderTopology A]
    {u : ℕ → A} {a : A} (hu : Tendsto u atTop (𝓝 a)) (hlt : ∀ n, u n < a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (u ∘ φ) := by
  have hex : ∀ n, ∃ m, n < m ∧ u n < u m := by
    intro n
    exact ((eventually_gt_atTop n).and ((tendsto_order.mp hu).1 (u n) (hlt n))).exists
  choose step hstep hinc using hex
  let φ : ℕ → ℕ := fun n => Nat.recOn n 0 (fun _ k => step k)
  exact ⟨φ, strictMono_nat_of_lt_succ (fun n => hstep (φ n)),
    strictMono_nat_of_lt_succ (fun n => hinc (φ n))⟩

/-- A sequence approaching a strict lower bound has a strictly decreasing subsequence. -/
theorem Tendsto.exists_strictAnti_subsequence_of_forall_gt
    {A : Type*} [LinearOrder A] [TopologicalSpace A] [OrderTopology A]
    {u : ℕ → A} {a : A} (hu : Tendsto u atTop (𝓝 a)) (hgt : ∀ n, a < u n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (u ∘ φ) :=
  Tendsto.exists_strictMono_subsequence_of_forall_lt (A := Aᵒᵈ) hu hgt

/-- Left witnessing sequences can be required to be strictly increasing. -/
theorem hasLeftConvergentSequence_iff_strictMono
    {S : Set ℝ} {X : Type*} [TopologicalSpace X] (f : S → X) (t₀ : S) (a : X) :
    HasLeftConvergentSequence f t₀ a ↔
      comap (fun t : S => (t : ℝ)) (𝓝[<] (t₀ : ℝ)) = ⊥ ∨
        ∃ u : ℕ → S, StrictMono u ∧ (∀ n, u n < t₀) ∧
          Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (t₀ : ℝ)) ∧
          Tendsto (fun n => f (u n)) atTop (𝓝 a) := by
  constructor
  · rintro (hl | ⟨u, hu, hut, huf⟩)
    · exact Or.inl hl
    · obtain ⟨φ, hφ, hφu⟩ := hut.exists_strictMono_subsequence_of_forall_lt hu
      exact Or.inr ⟨u ∘ φ, hφu, fun n => hu (φ n),
        hut.comp hφ.tendsto_atTop, huf.comp hφ.tendsto_atTop⟩
  · rintro (hl | ⟨u, _, hu, hut, huf⟩)
    · exact Or.inl hl
    · exact Or.inr ⟨u, hu, hut, huf⟩

/-- Right witnessing sequences can be required to be strictly decreasing. -/
theorem hasRightConvergentSequence_iff_strictAnti
    {S : Set ℝ} {X : Type*} [TopologicalSpace X] (f : S → X) (t₀ : S) (a : X) :
    HasRightConvergentSequence f t₀ a ↔
      comap (fun t : S => (t : ℝ)) (𝓝[>] (t₀ : ℝ)) = ⊥ ∨
        ∃ u : ℕ → S, StrictAnti u ∧ (∀ n, t₀ < u n) ∧
          Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (t₀ : ℝ)) ∧
          Tendsto (fun n => f (u n)) atTop (𝓝 a) := by
  constructor
  · rintro (hl | ⟨u, hu, hut, huf⟩)
    · exact Or.inl hl
    · obtain ⟨φ, hφ, hφu⟩ := hut.exists_strictAnti_subsequence_of_forall_gt hu
      exact Or.inr ⟨u ∘ φ, hφu, fun n => hu (φ n),
        hut.comp hφ.tendsto_atTop, huf.comp hφ.tendsto_atTop⟩
  · rintro (hl | ⟨u, _, hu, hut, huf⟩)
    · exact Or.inl hl
    · exact Or.inr ⟨u, hu, hut, huf⟩
end Filter
