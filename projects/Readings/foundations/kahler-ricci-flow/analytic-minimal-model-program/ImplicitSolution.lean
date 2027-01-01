/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ExponentialComparison

/-! # Uniqueness and stability at one implicit step

The input need not be an admissible output. The translation argument
constructs the translated solution even if existence is known only at
the original input.
-/

open Set Filter

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- An admissible solution of the measure equation with input a. -/
def SolvesExponentialStep (P : Set (X → ℝ)) (m : (X → ℝ) → Measure X)
    (μ : Measure X) (h : ℝ) (a u : X → ℝ) : Prop :=
  u ∈ P ∧ m u = exponentialStep μ h a u

namespace SolvesExponentialStep

variable [TopologicalSpace X] {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
  {μ : Measure X} {h : ℝ} {a b u v : X → ℝ}

/-- A common translation of input and output preserves the equation. -/
theorem add_const (su : SolvesExponentialStep P m μ h a u)
    (hm : IsLocalFixedMass P m) (c : ℝ) :
    SolvesExponentialStep P m μ h (fun x => a x + c) (fun x => u x + c) := by
  obtain ⟨mem, eq⟩ := hm.translate u su.1 c
  refine ⟨mem, ?_⟩
  rw [eq, su.2]
  simp only [exponentialStep, add_sub_add_right_eq_sub]

variable [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]

/-- A comparison of inputs almost everywhere gives a pointwise comparison
of the continuous outputs. -/
theorem mono (su : SolvesExponentialStep P m μ h a u)
    (sv : SolvesExponentialStep P m μ h b v) (hm : IsLocalFixedMass P m)
    (hh : 0 < h) (ha : Measurable a) (hab : a ≤ᵐ[μ] b) : u ≤ v :=
  hm.le_of_exponential su.1 sv.1 hh ha hab su.2.ge sv.2.le

/-- The solution of the implicit measure equation is unique. -/
theorem unique (su : SolvesExponentialStep P m μ h a u)
    (sv : SolvesExponentialStep P m μ h a v) (hm : IsLocalFixedMass P m)
    (hh : 0 < h) (ha : Measurable a) : u = v :=
  le_antisymm (su.mono sv hm hh ha (Eventually.of_forall fun _ => le_rfl))
    (sv.mono su hm hh ha (Eventually.of_forall fun _ => le_rfl))

/-- Uniform errors are not amplified by a step. The bound on the inputs
is needed only almost everywhere. -/
theorem abs_sub_le (su : SolvesExponentialStep P m μ h a u)
    (sv : SolvesExponentialStep P m μ h b v) (hm : IsLocalFixedMass P m)
    (hh : 0 < h) (ha : Measurable a) (hb : Measurable b)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |a x - b x| ≤ B) (x : X) : |u x - v x| ≤ B := by
  have up : u x ≤ v x + B := by
    refine su.mono (sv.add_const hm B) hm hh ha ?_ x
    filter_upwards [hB] with y hy
    linarith [(abs_le.mp hy).2]
  have lo : v x ≤ u x + B := by
    refine sv.mono (su.add_const hm B) hm hh hb ?_ x
    filter_upwards [hB] with y hy
    linarith [(abs_le.mp hy).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SolvesExponentialStep

end MeasureTheory
