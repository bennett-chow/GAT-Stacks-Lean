/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic.Linarith

/-! # A uniform error bound for a sequence of local replacements

If the allowed increment is the drop in a positive remainder r, the
current function plus that remainder is decreasing. The supremum of
the current functions is therefore uniformly approximated everywhere,
including points where the replacements do not stabilize locally.
-/

open Filter Set
open scoped Topology

namespace Real

variable {Y : Type*}

/-- Each change is nonnegative and spends at most the drop in the
remaining error. -/
structure HasControlledIncrements (w : ℕ → Y → ℝ) (r : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ r i
  limit : Tendsto r atTop (𝓝 0)
  step : ∀ i y, w i y ≤ w (i + 1) y ∧ w (i + 1) y ≤ w i y + (r i - r (i + 1))

namespace HasControlledIncrements

variable {w : ℕ → Y → ℝ} {r : ℕ → ℝ}

/-- Every partial sum, even one earlier in the sequence, is bounded
by the current value plus the current remainder. -/
theorem bound (h : HasControlledIncrements w r) (i j : ℕ) (y : Y) :
    w j y ≤ w i y + r i := by
  rcases le_total j i with hj | hj
  · have mono : Monotone (fun k => w k y) :=
      monotone_nat_of_le_succ fun k => (h.step k y).1
    exact (mono hj).trans (le_add_of_nonneg_right (h.nonneg i))
  · have anti : Antitone (fun k => w k y + r k) :=
      antitone_nat_of_succ_le fun k => by linarith [(h.step k y).2]
    exact (le_add_of_nonneg_right (h.nonneg j)).trans (anti hj)

/-- The pointwise supremum lies within the current remaining error. -/
theorem sandwich (h : HasControlledIncrements w r) (i : ℕ) (y : Y) :
    w i y ≤ ⨆ j, w j y ∧ (⨆ j, w j y) ≤ w i y + r i := by
  have upper : ∀ j, w j y ≤ w i y + r i := fun j => h.bound i j y
  have bounded : BddAbove (range fun j => w j y) := ⟨w i y + r i, forall_mem_range.mpr upper⟩
  exact ⟨le_ciSup bounded i, ciSup_le upper⟩

/-- The same remainder works on the entire ambient space. -/
theorem uniform (h : HasControlledIncrements w r) :
    TendstoUniformly w (fun y => ⨆ j, w j y) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  filter_upwards [h.limit.eventually (gt_mem_nhds he)] with i hi y
  obtain ⟨lo, up⟩ := h.sandwich i y
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr lo)]
  linarith

/-- Where the construction eventually stops, the last local value is
the actual limit. -/
theorem stable (h : HasControlledIncrements w r) {i : ℕ} {y : Y}
    (same : ∀ j ≥ i, w (j + 1) y = w j y) : (⨆ j, w j y) = w i y := by
  have he : ∀ j ≥ i, w j y = w i y := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (same j hj).trans ih
  exact tendsto_nhds_unique (h.uniform.tendsto_at y)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop i).mono fun j hj => (he j hj).symm))

end HasControlledIncrements

end Real
