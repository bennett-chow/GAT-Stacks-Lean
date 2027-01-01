/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ImplicitSolution

/-! # From prescribed volume to the positive exponential equation

A constant multiple of the reference volume gives an exact step
at a known input. Contraction then controls every other solution.
-/

open Real Set

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {ν : Measure X}
  {v u w : X → ℝ} {h c V W : ℝ}

/-- The normalization multiplier is converted into an additive
translation of the output alone. -/
theorem IsLocalFixedMass.prescribed_step (hm : IsLocalFixedMass P m)
    (hw : w ∈ P) (mass : m w = ν.withDensity fun _ => ENNReal.ofReal c)
    (hh : 0 < h) (hc : 0 < c) :
    SolvesExponentialStep P m ν h w (fun x => w x + 2 * h * log c) := by
  obtain ⟨mem, eq⟩ := hm.translate w hw (2 * h * log c)
  refine ⟨mem, ?_⟩
  rw [eq, mass]
  unfold exponentialStep
  have ident (x : X) : (w x + 2 * h * log c - w x) / (2 * h) = log c := by
    rw [add_sub_cancel_left]
    field_simp
  simp only [ident, exp_log hc]

variable [OpensMeasurableSpace X] [ν.IsOpenPosMeasure]

/-- A one-sided normalization of w saves a second copy of W. -/
theorem SolvesExponentialStep.prescribed_center
    (sol : SolvesExponentialStep P m ν h v u) (hm : IsLocalFixedMass P m)
    (hw : w ∈ P) (mass : m w = ν.withDensity fun _ => ENNReal.ofReal c)
    (hh : 0 < h) (hc : 0 < c) (hv : Measurable v)
    (vb : ∀ x, |v x| ≤ V) (wb : ∀ x, -W ≤ w x ∧ w x ≤ 0) (x : X) :
    |u x - 2 * h * log c| ≤ V + W := by
  have ref := hm.prescribed_step hw mass hh hc
  have mw := (hm.continuous w hw).measurable
  have up : u x ≤ w x + 2 * h * log c + (V + W) := by
    refine sol.mono (ref.add_const hm (V + W)) hm hh hv ?_ x
    exact Filter.Eventually.of_forall fun y => by linarith [(abs_le.mp (vb y)).2, (wb y).1]
  have lo : w x + 2 * h * log c ≤ u x + V := by
    refine ref.mono (sol.add_const hm V) hm hh mw ?_ x
    exact Filter.Eventually.of_forall fun y => by linarith [(abs_le.mp (vb y)).1, (wb y).2]
  exact abs_le.mpr ⟨by linarith [(wb x).1], by linarith [(wb x).2]⟩

end MeasureTheory
