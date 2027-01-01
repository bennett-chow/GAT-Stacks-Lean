import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Finite norm arithmetic; constants are chosen before the input. -/
namespace Smoothability.DiracSmoothH2

/-- Finitely many proved uniform estimates give a uniform estimate of the
actual unaveraged finite sum. -/
theorem exists_finite_sum_bound {S J : Type*} [Fintype J]
    (f : J → S → ℝ) (N : S → ℝ)
    (h : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ s, f j s ≤ B * N s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, (∑ j, f j s) ≤ B * N s := by
  classical
  choose B hB h using h
  refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ => hB j), ?_⟩
  intro s
  simpa only [Finset.sum_mul] using Finset.sum_le_sum (fun j _ => h j s)

/-- A genuine H2 norm decomposition and a proved finite second-jet estimate
give the claimed smooth graph bound. -/
theorem exists_norm_bound_of_finite_sum {S : Type*} (L N D Q : S → ℝ)
    (hD : ∀ s, 0 ≤ D s) (hL : ∀ s, L s ≤ N s + Q s)
    (hQ : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, Q s ≤ B * (N s + D s)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, L s ≤ B * (N s + D s) := by
  obtain ⟨B, hB, hQ⟩ := hQ
  refine ⟨1 + B, add_nonneg zero_le_one hB, ?_⟩
  intro s
  have hh := hL s
  have hq := hQ s
  have hd := hD s
  nlinarith

end Smoothability.DiracSmoothH2
