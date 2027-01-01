/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MovingStart
import RicciFlow.Analysis.Elliptic.RegularRestart

/-! # Identification on regular compact sets, uniformly over positive nodes -/

open Set Filter
open scoped Topology

namespace MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  {μ : Measure X} {n : ℕ} {q : X → Y} {g : X → ℝ} {F D : ℝ × X → ℝ}
  {N : ℕ → ℕ} {τ : ℕ → ℕ → ℝ} {u : ℕ → ℕ → X → ℝ} {T b : ℝ}

/-- Data of a refining family. The pole and the bounds can depend on
the positive time cut l. Only the starting value of the smooth
comparison grid has to approximate the corresponding actual node. -/
structure HasCentralGrids (μ : Measure X) (n : ℕ) (q : X → Y) (g : X → ℝ)
    (T b : ℝ) (F D : ℝ × X → ℝ) (N : ℕ → ℕ) (τ : ℕ → ℕ → ℝ)
    (u : ℕ → ℕ → X → ℝ) : Prop where
  proper : T < b
  regular : Complex.HasRegularTimes b F D
  initial : HasInitialBarriers (positiveNodeFilter N τ) (Function.uncurry τ)
    μ n q g (fun p _ => u p.1 p.2)
  mesh : ∀ h : ℝ, 0 < h → ∀ᶠ i in atTop, τ i 0 = 0 ∧ τ i (N i) ≤ T ∧
    ∀ j < N i, τ i j < τ i (j + 1) ∧ τ i (j + 1) - τ i j < h
  tails : ∀ l ∈ Ioo 0 T, ∃ (ℓ : X → ℝ) (M : ℝ),
    Continuous ℓ ∧ (∀ x, ℓ x ≤ 0) ∧ (∀ r, IsCompact {x | r ≤ ℓ x}) ∧
    (∀ s ∈ Ioo 0 b, ∀ x, |F (s, x)| ≤ M) ∧
    ∀ᶠ i in atTop, ∀ k ≤ N i, l ≤ τ i k →
      HasRegularRestarts μ n b M F D ℓ (N i - k)
        (fun j => τ i (k + j)) (fun j => u i (k + j))

/-- A comparison trajectory can be stopped at any earlier node. -/
theorem HasRegularRestarts.truncate {M : ℝ} {ℓ : X → ℝ} {m k : ℕ}
    {t : ℕ → ℝ} {w : ℕ → X → ℝ}
    (h : HasRegularRestarts μ n b M F D ℓ m t w) (le : k ≤ m) :
    HasRegularRestarts μ n b M F D ℓ k t w := by
  intro δ hd
  obtain ⟨v, same, init, reg⟩ := h δ hd
  exact ⟨v, fun j hj => same j (hj.trans_le le), init,
    fun j hj => reg.continuous j (hj.trans le), fun j hj => reg.bound j (hj.trans le),
    fun j hj => reg.step j (hj.trans_le le)⟩

variable [OpensMeasurableSpace X] [CompactSpace Y] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Uniform in all nodes at or beyond any positive cut. Only the
prescribed solution is assumed to have its initial trace. -/
theorem HasCentralGrids.uniform (data : HasCentralGrids μ n q g T b F D N τ u)
    (trace : TendstoUniformly (fun t x => F (t, x)) g (𝓝[>] 0))
    {K : Set X} (hk : IsCompact K) {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j ≤ N i, a ≤ τ i j →
      ∀ x ∈ K, |u i j x - F (τ i j, x)| ≤ ε := by
  obtain ⟨r, hr, early⟩ := data.initial.common_window trace (half_pos he)
  by_cases ht : a ≤ T
  · obtain ⟨l, hl, small⟩ := exists_between (lt_min ha hr)
    have la := (lt_min_iff.mp small).1
    have lr := (lt_min_iff.mp small).2
    obtain ⟨ℓ, M, pole, neg, compact, bound, tails⟩ := data.tails l ⟨hl, la.trans_le ht⟩
    obtain ⟨h, hh, cmp⟩ := grid_error_of_regular_restarts μ data.regular bound pole neg
      compact hk hl data.proper ((ha.trans_le ht).trans data.proper) n (half_pos he)
    filter_upwards [tails, data.mesh _ (lt_min hh (sub_pos.mpr lr))] with i tail mesh
    obtain ⟨zero, stop, fine⟩ := mesh
    have mono : MonotoneOn (τ i) (Iic (N i)) :=
      (strictMonoOn_Iic_of_lt_succ (fun j hj => (fine j hj).1)).monotoneOn
    intro j hj after
    obtain ⟨k, kj, lo, hi⟩ := exists_node_in_Ico
      (show τ i 0 < l by rwa [zero]) (la.le.trans after)
      (fun m hm => (lt_min_iff.mp (fine m (hm.trans_le hj)).2).2)
    have base := early i k (kj.trans hj) ⟨hl.trans_le lo, by linarith⟩
    have last := (mono hj (mem_Iic.mpr le_rfl) hj).trans stop
    have est := cmp ((tail k (kj.trans hj) lo).truncate (Nat.sub_le_sub_right hj k))
      (by simpa using lo) (by simpa [Nat.add_sub_of_le kj] using last)
      (fun m hm => by
        have step := fine (k + m) (by omega)
        exact ⟨step.1, (lt_min_iff.mp step.2).1⟩)
      (half_pos he).le (by simpa using base)
    simpa [Nat.add_sub_of_le kj, add_halves] using est
  filter_upwards [data.mesh 1 zero_lt_one] with i mesh
  have mono : MonotoneOn (τ i) (Iic (N i)) :=
    (strictMonoOn_Iic_of_lt_succ (fun j hj => (mesh.2.2 j hj).1)).monotoneOn
  intro j hj after
  exact (ht (after.trans ((mono hj (mem_Iic.mpr le_rfl) hj).trans mesh.2.1))).elim

end MeasureTheory
