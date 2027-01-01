/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Actual supremum of time displacement on a compact interval
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set
namespace Real
/-- Actual supremum of the time displacement from a reference slice. -/
def timeDisplacementSup (a b t₀ : ℝ) : ℝ := sSup ((fun r => |r-t₀|) '' Icc a b)

/-- Every time displacement is bounded by its actual compact-interval supremum. -/
theorem abs_sub_le_timeDisplacementSup {a b t₀ t : ℝ} (ht : t ∈ Icc a b) :
    |t-t₀| ≤ timeDisplacementSup a b t₀ := by
  apply le_csSup ?_ (mem_image_of_mem _ ht)
  exact isCompact_Icc.bddAbove_image ((continuous_id.sub continuous_const).abs.continuousOn)

/-- The actual time radius is nonnegative, including a singleton interval. -/
theorem timeDisplacementSup_nonneg {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) :
    0 ≤ timeDisplacementSup a b t₀ := by
  simpa only [sub_self,abs_zero] using abs_sub_le_timeDisplacementSup (t₀ := t₀) ht₀

/-- The supremum is exactly the maximum of the two endpoint displacements. -/
theorem timeDisplacementSup_eq_max {a b t₀ : ℝ} (hab : a ≤ b) :
    timeDisplacementSup a b t₀ = max |a-t₀| |b-t₀| := by
  apply le_antisymm
  · change sSup ((fun r => |r-t₀|) '' Icc a b) ≤ _
    apply csSup_le (s := (fun r : ℝ => |r-t₀|) '' Icc a b)
      ⟨|a-t₀|,⟨a,⟨le_rfl,hab⟩,rfl⟩⟩
    rintro _ ⟨r,hr,rfl⟩
    apply abs_le.mpr
    constructor
    · have ha := neg_abs_le (a-t₀)
      have hm := le_max_left |a-t₀| |b-t₀|
      linarith [hr.1]
    · have hb := le_abs_self (b-t₀)
      have hm := le_max_right |a-t₀| |b-t₀|
      linarith [hr.2]
  · exact max_le (abs_sub_le_timeDisplacementSup (left_mem_Icc.mpr hab))
      (abs_sub_le_timeDisplacementSup (right_mem_Icc.mpr hab))

/-- A singleton interval has only its endpoint displacement. -/
@[simp] theorem timeDisplacementSup_self (a t₀ : ℝ) :
    timeDisplacementSup a a t₀ = |a-t₀| := by
  rw [timeDisplacementSup_eq_max le_rfl,max_self]

end Real
