/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ImplicitSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A static ceiling in a larger class

The comparison takes place in the larger class. It suffices for the
mass in that class to dominate the evolving mass at the new solution.
The shifted ceiling need not belong to the evolving class.
-/

open Real Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {P Q : Set (X → ℝ)} {m l : (X → ℝ) → Measure X} {μ : Measure X} [μ.IsOpenPosMeasure]
  {u w W : X → ℝ} {s t D : ℝ}

/-- The static mass bound exp(D/2) is exactly the exponential
step density of the ceiling translating with speed D. -/
theorem SolvesExponentialStep.static_ceiling
    (sol : SolvesExponentialStep P m μ (t - s) w u)
    (hm : IsLocalFixedMass Q l) (st : s < t) (mw : Measurable w)
    (hu : u ∈ Q) (dom : m u ≤ l u) (hw : W ∈ Q)
    (mass : l W ≤ μ.withDensity (fun _ => ENNReal.ofReal (exp (D / 2))))
    (prev : ∀ x, w x ≤ W x + D * s) : ∀ x, u x ≤ W x + D * t := by
  obtain ⟨mem, eq⟩ := hm.translate _ hw (D * t)
  refine hm.le_of_exponential hu mem (sub_pos.mpr st) mw (Eventually.of_forall prev)
    (sol.2.ge.trans dom) ?_
  rw [eq]
  have h := (sub_pos.mpr st).ne'
  refine mass.trans (withDensity_mono (Eventually.of_forall fun x => ?_))
  suffices exactSlope :
      (W x + D * t - (W x + D * s)) / (2 * (t - s)) = D / 2 by
    change ENNReal.ofReal (exp (D / 2)) ≤ ENNReal.ofReal
      (exp ((W x + D * t - (W x + D * s)) / (2 * (t - s))))
    rw [exactSlope]
  field_simp
  ring

end MeasureTheory
