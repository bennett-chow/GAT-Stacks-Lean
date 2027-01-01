/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.InitialMeshTrace

/-! # Locating a restart where both initial traces are accurate -/

open Filter Set
open scoped Topology

/-- Take the first grid point at or past a positive level. No lower
bound on the size of an individual step is needed. -/
theorem exists_node_in_Ico {τ : ℕ → ℝ} {N : ℕ} {a h : ℝ}
    (start : τ 0 < a) (stop : a ≤ τ N)
    (mesh : ∀ j < N, τ (j + 1) - τ j < h) :
    ∃ j ≤ N, τ j ∈ Ico a (a + h) := by
  classical
  have ex : ∃ j, a ≤ τ j := ⟨N, stop⟩
  have le := Nat.find_min' ex stop
  have lo := Nat.find_spec ex
  refine ⟨Nat.find ex, le, lo, ?_⟩
  cases eq : Nat.find ex with
  | zero => rw [eq] at lo; exact (start.not_ge lo).elim
  | succ j =>
    have prev := lt_of_not_ge (Nat.find_min ex (show j < Nat.find ex by omega))
    linarith [mesh j (by omega)]

namespace MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]

/-- Approach zero through positive times of actual nodes, including
intermediate nodes. The first index selects the partition. -/
def positiveNodeFilter (N : ℕ → ℕ) (τ : ℕ → ℕ → ℝ) : Filter (ℕ × ℕ) :=
  comap (Function.uncurry τ) (𝓝[>] (0 : ℝ)) ⊓ 𝓟 {p | p.2 ≤ N p.1}

/-- One time window works for all sufficiently early nodes of all
partitions. Here the trace of the prescribed solution is an input,
whereas the numerical trace follows from the discrete barriers. -/
theorem HasInitialBarriers.common_window [OpensMeasurableSpace X] [CompactSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {N : ℕ → ℕ} {τ : ℕ → ℕ → ℝ} {n : ℕ} {q : X → Y} {g : X → ℝ}
    {u : ℕ → ℕ → X → ℝ} {F : ℝ × X → ℝ}
    (barriers : HasInitialBarriers (positiveNodeFilter N τ) (Function.uncurry τ)
      μ n q g (fun p _ => u p.1 p.2))
    (trace : TendstoUniformly (fun t x => F (t, x)) g (𝓝[>] 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, j ≤ N i → τ i j ∈ Ioo 0 r →
      ∀ x, |u i j x - F (τ i j, x)| ≤ ε := by
  have lim : Tendsto (Function.uncurry τ) (positiveNodeFilter N τ) (𝓝[>] 0) :=
    tendsto_comap.mono_left inf_le_left
  have tr := barriers.trace (lim.mono_right nhdsWithin_le_nhds)
    ((lim.eventually self_mem_nhdsWithin).mono fun _ h => le_of_lt h) (half_pos he)
  rw [positiveNodeFilter, eventually_inf_principal, eventually_comap] at tr
  have sol := Metric.tendstoUniformly_iff.mp trace _ (half_pos he)
  obtain ⟨r, hr, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (tr.and sol)
  refine ⟨r, hr, ?_⟩
  intro i j hj ht x
  obtain ⟨h₁, h₂⟩ := sub ht
  have num := h₁ (i, j) rfl hj 0 x
  have exactFlow := h₂ x
  rw [Real.dist_eq] at exactFlow
  exact (abs_sub_le _ (g x) _).trans (by linarith)

end MeasureTheory
