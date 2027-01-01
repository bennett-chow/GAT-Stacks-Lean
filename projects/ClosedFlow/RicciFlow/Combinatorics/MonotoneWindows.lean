/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Counting large overlapping increments of a bounded monotone sequence -/

set_option autoImplicit false
open scoped BigOperators

namespace Finset

/-- Overlap costs only the window width, independently of the number
of windows. No monotonicity is needed for this total-sum bound. -/
theorem sum_range_window_le (f : ℕ → ℝ) (m w : ℕ) {L U : ℝ}
    (hlo : ∀ j, L ≤ f j) (hhi : ∀ j, f j ≤ U) :
    ∑ j ∈ range m, (f (j + w) - f j) ≤ (w : ℝ) * (U - L) := by
  have heq : ∑ j ∈ range m, (f (j + w) - f j) =
      ∑ j ∈ range w, (f (j + m) - f j) := by
    have h₁ := sum_range_add f m w
    have h₂ := sum_range_add f w m
    rw [Nat.add_comm w m] at h₂
    have h₁' : (∑ j ∈ range (m + w), f j) =
        (∑ j ∈ range m, f j) + ∑ j ∈ range w, f (j + m) := by
      simpa only [Nat.add_comm] using h₁
    have h₂' : (∑ j ∈ range (m + w), f j) =
        (∑ j ∈ range w, f j) + ∑ j ∈ range m, f (j + w) := by
      simpa only [Nat.add_comm] using h₂
    rw [sum_sub_distrib, sum_sub_distrib]
    linarith only [h₁', h₂']
  rw [heq]
  calc
    _ ≤ ∑ _j ∈ range w, (U - L) := sum_le_sum (fun j _ => sub_le_sub (hhi _) (hlo j))
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]

/-- A fixed positive increment can occur in only boundedly many
length-w windows of a bounded monotone real sequence. -/
theorem card_filter_range_le_of_monotone_window (f : ℕ → ℝ) (m w : ℕ)
    {L U η : ℝ} (hmono : Monotone f) (hlo : L ≤ f 0) (hhi : ∀ j, f j ≤ U)
    (hη : 0 < η) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ j, P j → η ≤ f (j + w) - f j) :
    ((range m).filter P).card ≤ Nat.floor ((w : ℝ) * (U - L) / η) := by
  have hsum : (((range m).filter P).card : ℝ) * η ≤ (w : ℝ) * (U - L) := by
    calc
      _ = ∑ _j ∈ (range m).filter P, η := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ (range m).filter P, (f (j + w) - f j) :=
        sum_le_sum (fun j hj => hP j (mem_filter.mp hj).2)
      _ ≤ ∑ j ∈ range m, (f (j + w) - f j) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun j _ _ => sub_nonneg.mpr (hmono (Nat.le_add_right j w)))
      _ ≤ _ := sum_range_window_le f m w (fun j => hlo.trans (hmono (Nat.zero_le j))) hhi
  exact Nat.le_floor ((le_div_iff₀ hη).mpr hsum)

/-- Discarding an initial block of h indices costs at most h, even when
m<h. This keeps the later uniform bound valid at every finite depth. -/
theorem card_filter_range_le_prefix_add_shift (P : ℕ → Prop) [DecidablePred P] (m h : ℕ) :
    ((range m).filter P).card ≤ h + ((range m).filter (fun j => P (j + h))).card := by
  calc
    _ ≤ ((range (h + m)).filter P).card :=
      card_le_card (filter_subset_filter _ (range_mono (Nat.le_add_left m h)))
    _ = ((range h).filter P).card + ((range m).filter (fun j => P (j + h))).card := by
      simp only [card_filter]
      rw [sum_range_add]
      simp only [Nat.add_comm h]
    _ ≤ _ := Nat.add_le_add_right ((card_le_card (filter_subset _ _)).trans_eq (card_range h)) _

end Finset
