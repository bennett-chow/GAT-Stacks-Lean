/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Backward time on a closed interval

The deterministic clock runs at unit speed until it reaches the initial
endpoint and then stays there. Its semigroup and displacement bounds are
used when a diffusion on a finite slab is realized on nonnegative time.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal Topology
namespace RicciFlow.Probability
variable {a b : ℝ}

/-- Unit-speed backward translation, stopped at the initial endpoint. -/
def backwardClock (h : ℝ≥0) (r : Icc a b) : Icc a b :=
  ⟨max a ((r : ℝ) - h), le_max_left _ _,
    max_le (r.property.1.trans r.property.2)
      ((sub_le_self _ h.coe_nonneg).trans r.property.2)⟩

/-- The clock has the explicit clamped real-time coordinate. -/
@[simp] theorem backwardClock_coe (h : ℝ≥0) (r : Icc a b) :
    (backwardClock h r : ℝ) = max a ((r : ℝ) - h) := rfl

/-- Zero elapsed time preserves the time coordinate. -/
@[simp] theorem backwardClock_zero (r : Icc a b) : backwardClock 0 r = r := by
  apply Subtype.ext
  simp only [backwardClock_coe, NNReal.coe_zero, sub_zero, max_eq_right r.property.1]

/-- The clock never moves to a later time. -/
theorem backwardClock_le (h : ℝ≥0) (r : Icc a b) : backwardClock h r ≤ r :=
  max_le r.property.1 (sub_le_self _ h.coe_nonneg)

/-- Successive elapsed times compose by addition, including after stopping. -/
@[simp] theorem backwardClock_add (h k : ℝ≥0) (r : Icc a b) :
    backwardClock (h + k) r = backwardClock k (backwardClock h r) := by
  apply Subtype.ext
  simp only [backwardClock_coe, NNReal.coe_add]
  rw [← max_sub_sub_right, ← max_assoc,
    max_eq_left (sub_le_self a k.coe_nonneg)]
  congr 1
  ring

/-- Joint continuity in elapsed time and the initial clock value. -/
theorem continuous_backwardClock :
    Continuous (fun p : ℝ≥0 × Icc a b => backwardClock p.1 p.2) :=
  (continuous_const.max (continuous_subtype_val.comp continuous_snd |>.sub
    (NNReal.continuous_coe.comp continuous_fst))).subtype_mk _

/-- The clock displacement is bounded by elapsed time. -/
theorem backwardClock_dist_le (h : ℝ≥0) (r : Icc a b) :
    dist (backwardClock h r) r ≤ h := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
    (show (backwardClock h r : ℝ) ≤ (r : ℝ) from backwardClock_le h r))]
  have hm : (r : ℝ) - h ≤ (backwardClock h r : ℝ) := le_max_right _ _
  linarith only [hm]

/-- The clock displacement is also bounded by the interval length. -/
theorem backwardClock_dist_le_length (h : ℝ≥0) (r : Icc a b) :
    dist (backwardClock h r) r ≤ b - a := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
    (show (backwardClock h r : ℝ) ≤ (r : ℝ) from backwardClock_le h r))]
  have hl := (backwardClock h r).property.1
  have hr := r.property.2
  linarith only [hl, hr]
end RicciFlow.Probability
