/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial point selection by an approximate supremum

A bounded height function has a point at which its height controls all earlier
points within a prescribed increase of a radial function. The proof keeps the
radial budget as an invariant and uses one approximate supremum, without an
iterative selection sequence. No metric or Ricci-flow assumptions are needed.
-/

open Set

namespace RicciFlow.Analysis

/-- Select a point with doubled-height control and a retained radial budget.
The base height is positive; heights elsewhere may have either sign.
The nonnegative parameter `A` also permits the zero-width case. -/
theorem exists_radial_doubling_point
    {X T : Type*} [Preorder T] (S : Set X)
    (height radial : X → ℝ) (time : X → T)
    (hbounded : BddAbove (height '' S))
    {x₀ : X} (hx₀ : x₀ ∈ S) (hx₀_pos : 0 < height x₀)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ x ∈ S, time x ≤ time x₀ ∧ height x₀ ≤ height x ∧
      radial x + 2 * A / height x ≤ radial x₀ + 2 * A / height x₀ ∧
      ∀ y ∈ S, time y ≤ time x →
        radial y ≤ radial x + A / height x → height y ≤ 2 * height x := by
  classical
  let F : Set X := {x ∈ S | time x ≤ time x₀ ∧ height x₀ ≤ height x ∧
    radial x + 2 * A / height x ≤ radial x₀ + 2 * A / height x₀}
  have hF₀ : x₀ ∈ F := ⟨hx₀, le_rfl, le_rfl, le_rfl⟩
  have hFsub : F ⊆ S := fun x hx => hx.1
  have hFbounded : BddAbove (height '' F) := hbounded.mono (image_mono hFsub)
  have hFnonempty : (height '' F).Nonempty := ⟨height x₀, mem_image_of_mem height hF₀⟩
  have hsup : 0 < sSup (height '' F) :=
    hx₀_pos.trans_le (le_csSup hFbounded (mem_image_of_mem height hF₀))
  obtain ⟨v, hv, hvlarge⟩ := exists_lt_of_lt_csSup hFnonempty (half_lt_self hsup)
  obtain ⟨x, hx, rfl⟩ := hv
  refine ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, ?_⟩
  intro y hy htime hradial
  by_contra hbad
  have hdouble : 2 * height x < height y := lt_of_not_ge hbad
  have hxpos : 0 < height x := hx₀_pos.trans_le hx.2.2.1
  have hypos : 0 < height y := by linarith
  have hbudget : 2 * A / height y ≤ A / height x := by
    apply (div_le_div_iff₀ hypos hxpos).2
    nlinarith [mul_le_mul_of_nonneg_left hdouble.le hA]
  have hyF : y ∈ F := by
    refine ⟨hy, htime.trans hx.2.1, ?_, ?_⟩
    · exact hx.2.2.1.trans (by linarith)
    · have hsum : A / height x + A / height x = 2 * A / height x := by ring
      linarith [hx.2.2.2]
  have hy_le := le_csSup hFbounded (mem_image_of_mem height hyF)
  linarith

end RicciFlow.Analysis
