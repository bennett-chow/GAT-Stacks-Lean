/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimization of a coercive quadratic functional

A symmetric coercive bounded bilinear form on a real Hilbert space gives a unique
minimizer of `B v v + 2 * ℓ v`. The minimizer is the Lax–Milgram solution with
right hand side `-ℓ`. The exact energy gap proves uniqueness and invariance under
linear symmetries preserving the form and the functional.

This supplies the Hilbert-space step of the Gromov–Ruh blueprint's variational
correction (`main28.tex`, Proposition `gr20:minimizer`). Construction of its
mean-zero Sobolev space and proof of coercivity remain geometric obligations.
-/

open scoped InnerProductSpace

namespace CoerciveQuadratic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The quadratic functional with linear term `2 * ℓ`. -/
noncomputable def objective (B : V →L[ℝ] V →L[ℝ] ℝ) (ℓ : V →L[ℝ] ℝ) (v : V) : ℝ :=
  B v v + 2 * ℓ v

variable [CompleteSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- The unique weak solution, obtained from Lax–Milgram and Riesz representation. -/
noncomputable def solution (hB : IsCoercive B) (ℓ : V →L[ℝ] ℝ) : V :=
  hB.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm (-ℓ))

/-- The Euler equation does not require symmetry of the bilinear form. -/
theorem euler (hB : IsCoercive B) (ℓ : V →L[ℝ] ℝ) (w : V) :
    B (solution hB ℓ) w = -ℓ w := by
  rw [← hB.continuousLinearEquivOfBilin_apply, solution,
    ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  rfl

/-- Every solution of the Euler equation is the constructed solution. -/
theorem eq_solution_of_euler (hB : IsCoercive B) (ℓ : V →L[ℝ] ℝ) {v : V}
    (hv : ∀ w, B v w = -ℓ w) : v = solution hB ℓ := by
  apply hB.continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro w
  rw [hB.continuousLinearEquivOfBilin_apply, hB.continuousLinearEquivOfBilin_apply,
    hv w, euler hB ℓ w]

/-- Exact completion of the square at the solution. -/
theorem objective_solution_add (hB : IsCoercive B) (ℓ : V →L[ℝ] ℝ)
    (hSymm : ∀ v w, B v w = B w v) (v : V) :
    objective B ℓ (solution hB ℓ + v) = objective B ℓ (solution hB ℓ) + B v v := by
  simp only [objective, map_add, add_apply]
  rw [hSymm v (solution hB ℓ), euler hB ℓ v]
  ring

/-- The energy difference from the minimizer is the bilinear energy of the difference. -/
theorem objective_eq_add_gap (hB : IsCoercive B) (ℓ : V →L[ℝ] ℝ)
    (hSymm : ∀ v w, B v w = B w v) (v : V) :
    objective B ℓ v = objective B ℓ (solution hB ℓ) +
      B (v - solution hB ℓ) (v - solution hB ℓ) := by
  have h := objective_solution_add hB ℓ hSymm (v - solution hB ℓ)
  rw [← add_sub_assoc, add_comm (solution hB ℓ) v, add_sub_cancel_right] at h
  exact h

/-- Coercivity gives the global minimizing inequality. -/
theorem objective_solution_le (hB : IsCoercive B) (ℓ : V →L[ℝ] ℝ)
    (hSymm : ∀ v w, B v w = B w v) (v : V) :
    objective B ℓ (solution hB ℓ) ≤ objective B ℓ v := by
  obtain ⟨c, hc, hco⟩ := hB
  rw [objective_eq_add_gap ⟨c, hc, hco⟩ ℓ hSymm v]
  have h := hco (v - solution ⟨c, hc, hco⟩ ℓ)
  have : 0 ≤ c * ‖v - solution ⟨c, hc, hco⟩ ℓ‖ *
      ‖v - solution ⟨c, hc, hco⟩ ℓ‖ := by positivity
  linarith

/-- The constructed solution is a global minimizer. -/
theorem isMinOn_solution (hB : IsCoercive B) (ℓ : V →L[ℝ] ℝ)
    (hSymm : ∀ v w, B v w = B w v) :
    IsMinOn (objective B ℓ) Set.univ (solution hB ℓ) :=
  fun v _ => objective_solution_le hB ℓ hSymm v

/-- Equality with the minimum characterizes the unique solution. -/
theorem objective_eq_minimum_iff (hB : IsCoercive B) (ℓ : V →L[ℝ] ℝ)
    (hSymm : ∀ v w, B v w = B w v) (v : V) :
    objective B ℓ v = objective B ℓ (solution hB ℓ) ↔ v = solution hB ℓ := by
  constructor
  · intro hv
    have hgap := objective_eq_add_gap hB ℓ hSymm v
    obtain ⟨c, hc, hco⟩ := hB
    have hn := norm_nonneg (v - solution ⟨c, hc, hco⟩ ℓ)
    have hb := hco (v - solution ⟨c, hc, hco⟩ ℓ)
    have hz : ‖v - solution ⟨c, hc, hco⟩ ℓ‖ = 0 := by
      by_contra hzero
      have hpos := lt_of_le_of_ne hn (Ne.symm hzero)
      have hp := mul_pos (mul_pos hc hpos) hpos
      linarith only [hb, hv, hgap, hp]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  · rintro rfl
    rfl

/-- Global minimization is equivalent to equality with the constructed minimizer. -/
theorem isMinOn_iff (hB : IsCoercive B) (ℓ : V →L[ℝ] ℝ)
    (hSymm : ∀ v w, B v w = B w v) (v : V) :
    IsMinOn (objective B ℓ) Set.univ v ↔ v = solution hB ℓ := by
  constructor
  · intro hv
    apply (objective_eq_minimum_iff hB ℓ hSymm v).mp
    exact le_antisymm (hv (Set.mem_univ _)) (objective_solution_le hB ℓ hSymm v)
  · rintro rfl
    exact isMinOn_solution hB ℓ hSymm

/-- A symmetric coercive quadratic functional on a real Hilbert space has one minimizer. -/
theorem existsUnique_minimizer (hB : IsCoercive B) (ℓ : V →L[ℝ] ℝ)
    (hSymm : ∀ v w, B v w = B w v) :
    ∃! v, IsMinOn (objective B ℓ) Set.univ v :=
  ⟨solution hB ℓ, isMinOn_solution hB ℓ hSymm,
    fun v hv => (isMinOn_iff hB ℓ hSymm v).mp hv⟩

/-- A symmetry preserving the bilinear form and linear functional fixes the solution.
It need not be an isometry, and symmetry of `B` is unnecessary. -/
theorem equivariant (hB : IsCoercive B) (ℓ : V →L[ℝ] ℝ) (e : V ≃L[ℝ] V)
    (hForm : ∀ v w, B (e v) (e w) = B v w) (hLinear : ∀ v, ℓ (e v) = ℓ v) :
    e (solution hB ℓ) = solution hB ℓ := by
  apply eq_solution_of_euler hB ℓ
  intro w
  have h := hForm (solution hB ℓ) (e.symm w)
  rw [e.apply_symm_apply] at h
  rw [h, euler]
  have hl := hLinear (e.symm w)
  rw [e.apply_symm_apply] at hl
  rw [hl]

/-- The solution satisfies the usual dual-norm bound for every valid coercivity constant. -/
theorem norm_solution_le (hB : IsCoercive B) (ℓ : V →L[ℝ] ℝ) {c : ℝ}
    (hc : 0 < c) (hCoercive : ∀ v, c * ‖v‖ * ‖v‖ ≤ B v v) :
    ‖solution hB ℓ‖ ≤ ‖ℓ‖ / c := by
  have hb := hCoercive (solution hB ℓ)
  rw [euler] at hb
  have hl := ℓ.le_opNorm (solution hB ℓ)
  have habs : -ℓ (solution hB ℓ) ≤ ‖ℓ (solution hB ℓ)‖ := neg_le_abs _
  by_cases hz : ‖solution hB ℓ‖ = 0
  · rw [hz]
    exact div_nonneg (norm_nonneg _) hc.le
  · have hn : 0 < ‖solution hB ℓ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply (le_div_iff₀ hc).mpr
    have hmul : (c * ‖solution hB ℓ‖) * ‖solution hB ℓ‖ ≤
        ‖ℓ‖ * ‖solution hB ℓ‖ := hb.trans (habs.trans hl)
    have hbound := (mul_le_mul_iff_left₀ hn).mp hmul
    nlinarith only [hbound]

end CoerciveQuadratic
