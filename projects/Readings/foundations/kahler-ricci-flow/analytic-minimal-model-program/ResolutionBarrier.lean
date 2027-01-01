/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ResolutionShift
import RicciFlow.Analysis.Elliptic.ResolutionSquare

/-! # Uniform control at a positive exponential step on a smooth resolution

The input and the normalizing multiplier are controlled separately.
The density relative to fixed smooth volume is that of the normalized
prescribed solution. No density bound for the unknown output is used.
-/

open Real Set

namespace MeasureTheory.SolvesExponentialStep

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {σ ν : Measure X} [IsFiniteMeasure σ] [ν.IsOpenPosMeasure]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
  {v u w f D G : X → ℝ} {a ε E L h c V R S q A : ℝ}

/-- The bound is uniform if the displayed scalar data are uniform.
The constant R controls the absolute logarithm of the multiplier. -/
theorem resolution_bound (sol : SolvesExponentialStep P m ν h v u)
    (hm : IsLocalFixedMass P m) (hw : w ∈ P)
    [IsFiniteMeasure (m w)] [(m w).IsOpenPosMeasure]
    (mass : m w = ν.withDensity fun _ => ENNReal.ofReal c)
    (hh : 0 < h) (hc : 0 < c) (logc : |log c| ≤ R)
    (hv : Measurable v) (vb : ∀ x, |v x| ≤ V)
    (energy : HasScalarEnergy (m w) (fun x => 1 - w x) D G q S)
    (hs : 1 ≤ S) (hq : 1 < q) (hA : 0 ≤ A) (lap : ∀ x, -A ≤ D x)
    (hf : Continuous f) (pos : ∀ x, 0 < f x) (ha : 0 < a) (he : 0 < ε)
    (vol : m w = σ.withDensity fun x => ENNReal.ofReal (f x))
    (alpha : (∫ x, exp (a * (1 - w x)) ∂σ) ≤ E)
    (power : (∫ x, f x ^ (1 + ε) ∂σ) ≤ L) (x : X) :
    |u x| ≤ V + (exp (powerRemainder (S * (A + 1)) q 0) *
      √(2 / min (a / 2) (ε * (a / 2)) ^ 2 * (E + L)) - 1) + 2 * h * R := by
  have bound := energy.prescribed_bound hs hq hA lap hf pos ha he vol alpha power
  have centered := sol.prescribed_center hm hw mass hh hc hv vb
    (fun y => ⟨(abs_le.mp (bound y)).1, by linarith [energy.lower y]⟩) x
  calc
    |u x| = |u x - 2 * h * log c + 2 * h * log c| := by rw [sub_add_cancel]
    _ ≤ _ := by
      refine (abs_add_le _ _).trans (add_le_add centered ?_)
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * h)]
      exact mul_le_mul_of_nonneg_left logc (by positivity)

end MeasureTheory.SolvesExponentialStep
