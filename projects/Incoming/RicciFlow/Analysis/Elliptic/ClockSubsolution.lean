/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LogarithmicClock
import RicciFlow.Analysis.Elliptic.ImplicitSolution

/-! # The lower barrier for one step

The mixed-volume estimate is needed only for the affine interpolation.
A spatially constant correction makes it a discrete subsolution.
-/

open Real Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {μ : Measure X} [μ.IsOpenPosMeasure]
  {u v w A : X → ℝ} {n : ℕ} {s t C a : ℝ}

/-- Compare the barrier with the actual solution at the next time.
No admissibility in the new class is required of the old value. -/
theorem SolvesExponentialStep.lower_clock
    (sol : SolvesExponentialStep P m μ (t - s) w u)
    (hm : IsLocalFixedMass P m) (hs : 0 ≤ s) (st : s < t) (ha : 0 < a)
    (mv : Measurable v) (ma : Measurable A) (cost : ∀ x, A x ≤ C + 2 * log a)
    (adm : (fun x => v x + t * A x) ∈ P)
    (mass : μ.withDensity (fun _ => ENNReal.ofReal (a * t ^ n)) ≤ m (fun x => v x + t * A x))
    (prev : ∀ x, v x + s * A x + lowerClock n C s ≤ w x) :
    ∀ x, v x + t * A x + lowerClock n C t ≤ u x := by
  obtain ⟨mem, eq⟩ := hm.translate _ adm (lowerClock n C t)
  refine hm.le_of_exponential mem sol.1 (sub_pos.mpr st)
    ((mv.add (measurable_const.mul ma)).add measurable_const)
    (Eventually.of_forall prev) ?_ sol.2.le
  rw [eq]
  exact le_trans (withDensity_mono (Eventually.of_forall fun x =>
    ENNReal.ofReal_le_ofReal (lowerClock_density hs st ha (cost x) n (v x)))) mass

end MeasureTheory
