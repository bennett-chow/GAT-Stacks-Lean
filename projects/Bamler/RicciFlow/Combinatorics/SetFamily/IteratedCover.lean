/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-! # Iterating finite covers with real cardinality bounds

The center set stays in the original set at every step. There is no
topological or measurability assumption and no integer rounding of the
per-step coefficients. This is the finite combinatorial iteration used
in Bamler III's preliminary quantitative-stratification argument.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Set

/-- Refining each member of a finite cover multiplies its real
cardinality bound by the per-member bound. -/
theorem exists_finset_cover_refinement
    {α : Type*} (Q : Set α) (U V : α → Set α) (u : Finset α)
    (huQ : (u : Set α) ⊆ Q) (hcover : Q ⊆ ⋃ x ∈ u, U x)
    (B : ℝ)
    (hstep : ∀ x ∈ Q, ∃ v : Finset α, (v : Set α) ⊆ Q ∧
      (v.card : ℝ) ≤ B ∧ Q ∩ U x ⊆ ⋃ y ∈ v, V y) :
    ∃ v : Finset α, (v : Set α) ⊆ Q ∧
      (v.card : ℝ) ≤ (u.card : ℝ) * B ∧ Q ⊆ ⋃ y ∈ v, V y := by
  classical
  choose v hvQ hvB hvcover using (fun x : {x // x ∈ u} => hstep x.1 (huQ x.2))
  refine ⟨u.attach.biUnion v, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hy
    exact hvQ x hx
  · calc
      ((u.attach.biUnion v).card : ℝ) ≤ ∑ x ∈ u.attach, ((v x).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := u.attach) (t := v))
      _ ≤ ∑ _x ∈ u.attach, B := Finset.sum_le_sum (fun x _ => hvB x)
      _ = (u.card : ℝ) * B := by simp
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hcover hz)
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hvcover ⟨x, hx⟩ ⟨hz, hzx⟩)
    exact mem_iUnion₂.mpr ⟨y,
      Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, hy⟩, hzy⟩

/-- Any finite sequence of local cover refinements gives a cover with
the product of their real cardinality bounds. The initial cover and all
later centers lie in Q. Empty sets and zero refinement steps are allowed. -/
theorem exists_finset_cover_iterated
    {α : Type*} (Q : Set α) (U : ℕ → α → Set α) (B : ℕ → ℝ)
    (u₀ : Finset α) (hu₀Q : (u₀ : Set α) ⊆ Q) (hcover₀ : Q ⊆ ⋃ x ∈ u₀, U 0 x)
    (m : ℕ) (hB : ∀ j < m, 0 ≤ B j)
    (hstep : ∀ j < m, ∀ x ∈ Q, ∃ v : Finset α, (v : Set α) ⊆ Q ∧
      (v.card : ℝ) ≤ B j ∧ Q ∩ U j x ⊆ ⋃ y ∈ v, U (j + 1) y) :
    ∃ v : Finset α, (v : Set α) ⊆ Q ∧
      (v.card : ℝ) ≤ (u₀.card : ℝ) * ∏ j ∈ Finset.range m, B j ∧
      Q ⊆ ⋃ y ∈ v, U m y := by
  induction m with
  | zero => exact ⟨u₀, hu₀Q, by simp, hcover₀⟩
  | succ m ih =>
      obtain ⟨u, huQ, hcard, hcover⟩ :=
        ih (fun j hj => hB j (Nat.lt_succ_of_lt hj))
          (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
      obtain ⟨v, hvQ, hvcard, hvcover⟩ := exists_finset_cover_refinement Q
        (U m) (U (m + 1)) u huQ hcover (B m) (hstep m (Nat.lt_succ_self m))
      refine ⟨v, hvQ, ?_, hvcover⟩
      calc
        (v.card : ℝ) ≤ (u.card : ℝ) * B m := hvcard
        _ ≤ ((u₀.card : ℝ) * ∏ j ∈ Finset.range m, B j) * B m :=
          mul_le_mul_of_nonneg_right hcard (hB m (Nat.lt_succ_self m))
        _ = (u₀.card : ℝ) * ∏ j ∈ Finset.range (m + 1), B j := by
          rw [Finset.prod_range_succ, mul_assoc]

end Set
