/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing horizontal estimate.
-/
import HorizontalInputs

/-! # Propagating the marked trace without repeated dimension loss -/

noncomputable section
open Filter Metric
open scoped ContDiff BigOperators

namespace MMPCheck

private theorem first_contraction {n : ℕ} (hn : 0 < n) {a Z B : ℝ} (ha : 0 < a)
    (s : Fin n → ℝ) (hs : (∑ i, s i) = Z)
    (hb : a * ∑ i, (s i) ^ 2 ≤ B) : a / n * Z ^ 2 ≤ B := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have bound : 0 ≤ ∑ i, ((s i) ^ 2 - (2 * (Z / n)) * s i + (Z / n) ^ 2) := by
    apply Finset.sum_nonneg
    intro i _
    nlinarith [sq_nonneg (s i - Z / n)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at bound
  have aux : Z ^ 2 / n ≤ ∑ i, (s i) ^ 2 := by
    field_simp at bound ⊢
    linarith
  calc
    _ = a * (Z ^ 2 / n) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left aux ha.le).trans hb

private theorem next_contraction {n : ℕ} {m Z B Z₀ : ℝ} (d s : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hs : ∀ i, 0 ≤ s i) (hz : (∑ i, s i) = Z)
    (hb : (∑ i, d i * s i) = B) (hold : (∑ i, s i / d i) = Z₀)
    (previous : m * Z₀ ≤ 1) (hm : 0 < m) : m * Z ^ 2 ≤ B := by
  have bound : 0 ≤ ∑ i, (d i * s i - (2 * (m * Z)) * s i + (m * Z) ^ 2 * (s i / d i)) := by
    apply Finset.sum_nonneg
    intro i _
    rw [show d i * s i - (2 * (m * Z)) * s i + (m * Z) ^ 2 * (s i / d i) =
        s i / d i * (d i - m * Z) ^ 2 by
      have := hd i
      field_simp
      ring]
    exact mul_nonneg (div_nonneg (hs i) (hd i).le) (sq_nonneg _)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hz, hb, hold] at bound
  linarith [mul_le_mul_of_nonneg_left previous (mul_nonneg hm.le (sq_nonneg Z))]

variable {X : Type*} [TopologicalSpace X]

private theorem penalized_node {C h m : ℝ} {S B : X → ℝ} (hh : 0 < h)
    (hm : 0 < m - C * h) (node : HorizontalNode C h S B)
    (lower : ∀ x, m * S x ^ 2 ≤ B x) (x : X) : (m - C * h) * S x ≤ 1 := by
  let : Nonempty X := ⟨x⟩
  obtain ⟨cs, pos, bd, ψ, Δ, K, cp, sign, pole, cost, bochner, max⟩ := node
  have cmp : Real.FlatTraceComparison h (m - C * h) 0 1 S := by
    refine ⟨pos, fun y => B y - C * h * S y ^ 2, fun _ => 0, Δ (Real.log ∘ S), ψ, K,
      sign, fun y => ?_, fun y => ?_, fun y => ?_, fun δ hd => ?_⟩
    · linarith [lower y]
    · simpa using (pos y).le
    · refine le_trans (le_of_eq ?_) (bochner y)
      have := pos y
      field_simp
      ring
    · obtain ⟨y, hy⟩ := Real.exists_log_pole_max cs pos bd cp pole hd
      refine ⟨y, ?_, hy⟩
      have lap := (max δ hd).2 y hy
      rw [(max δ hd).1 y] at lap
      linarith [mul_le_mul_of_nonneg_left (cost y) hd.le]
  simpa using cmp.trace_le hh hm le_rfl zero_lt_one x

/-- The pole loss is removed separately at each node before induction.
The coefficients after the first contraction decrease by C h per step. -/
theorem horizontal_recurrence (X : Type*) [TopologicalSpace X] : HorizontalRecurrence X := by
  intro n N a C h S B hn hN ha hc hh small nodes
  obtain ⟨node, first, later⟩ := nodes
  have good (k : ℕ) (hk : k ≤ N) : 0 < a / n - C * (k * h) := by
    have le : (k : ℝ) ≤ N := by exact_mod_cast hk
    exact sub_pos.mpr (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le hh.le) hc) small)
  have spec (k : ℕ) (hk : 0 < k) (hkn : k ≤ N) (x : X) :
      (a / n - C * (k * h)) * S k x ≤ 1 := by
    induction k generalizing x with
    | zero => exact (lt_irrefl _ hk).elim
    | succ k ih =>
      have eq : a / n - C * ((↑(k+1 : ℕ) : ℝ) * h) =
          (a / n - C * (k * h)) - C * h := by push_cast; ring
      have pos := good (k+1) hkn
      rw [eq] at pos ⊢
      apply penalized_node hh pos (node (k+1) hk hkn) _ x
      intro y
      by_cases hk0 : k = 0
      · subst k
        obtain ⟨s, hs, hb⟩ := first y
        simpa using first_contraction hn ha s hs hb
      · have le := (Nat.le_succ k).trans hkn
        have hp := Nat.pos_of_ne_zero hk0
        obtain ⟨d, s, hd, hs, hz, hb, hold⟩ := later k hp hkn y
        exact next_contraction d s hd hs hz hb hold (ih hp le y) (good k le)
  refine ⟨spec, fun x σ G hg hσ => ?_⟩
  have pos := good N le_rfl
  linarith [mul_le_mul_of_nonneg_left hσ pos.le,
    mul_le_mul_of_nonneg_right (spec N hN le_rfl x) hg]

end MMPCheck
