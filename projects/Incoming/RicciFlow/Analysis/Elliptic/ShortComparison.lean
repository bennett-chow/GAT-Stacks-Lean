/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StepReparametrize

/-! # A uniform bound from a single shorter solution

The auxiliary condition R records the geometry, if any, of the short
steps. It refers to the actual time, input and output. It is never imposed
on an input after its clock has been changed.
-/

open Set Filter

namespace MeasureTheory

/-- Solve with a continuous approximation to the scaled input and
retain the extra data attached to that particular solution. -/
def HasShortSolutions {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : Set (X → ℝ)) (m : (X → ℝ) → Measure X) (μ : Measure X) (h : ℝ) (v : X → ℝ)
    (R : ℝ → (X → ℝ) → (X → ℝ) → Prop) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ a u : X → ℝ,
    Continuous a ∧ (∀ x, |a x - (1 - t) * v x| ≤ t) ∧
    SolvesExponentialStep P m μ ((1 - t) * h) a u ∧ R ((1 - t) * h) a u

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {μ : Measure X} [μ.IsOpenPosMeasure]
  {h t : ℝ} {v a u b w : X → ℝ} {R : ℝ → (X → ℝ) → (X → ℝ) → Prop}

/-- A fixed comparison pair controls every shorter solution. The anchor
need only have finite input error E and output bound B. -/
theorem SolvesExponentialStep.short_bound {B E : ℝ}
    (base : SolvesExponentialStep P m μ h b w) (hm : IsLocalFixedMass P m) (hh : 0 < h)
    (hb : Continuous b) (hbw : ∀ x, |w x| ≤ B) (err : ∀ x, |b x - v x| ≤ E)
    (ht : 0 < t) (half : t ≤ 1 / 2) (ha : Continuous a)
    (close : ∀ x, |a x - (1 - t) * v x| ≤ t)
    (sol : SolvesExponentialStep P m μ ((1 - t) * h) a u) (x : X) :
    |u x| ≤ 1 + E + 2 * B := by
  have h1 : t < 1 := by linarith
  have hp := sub_pos.mpr h1
  have hc : Continuous (fun y => (1 - t) * b y + t * w y) :=
    (continuous_const.mul hb).add (continuous_const.mul (hm.continuous _ base.1))
  have diff : |u x - w x| ≤ 1 + E + B := by
    refine sol.abs_sub_le (base.shorten hh h1) hm (mul_pos hp hh) ha.measurable hc.measurable
      (Eventually.of_forall fun y => ?_) x
    have aux := _root_.abs_sub_le (a y) ((1 - t) * v y) ((1 - t) * b y + t * w y)
    have second : |(1 - t) * v y - ((1 - t) * b y + t * w y)| ≤ (1 - t) * E + t * B := by
      rw [← sub_sub, ← mul_sub]
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_pos hp, abs_sub_comm]
      exact add_le_add (mul_le_mul_of_nonneg_left (err y) hp.le)
        (mul_le_mul_of_nonneg_left (hbw y) ht.le)
    refine aux.trans ((add_le_add (close y) second).trans ?_)
    nlinarith [(abs_nonneg _).trans (err y), (abs_nonneg _).trans (hbw y)]
  exact (abs_le.mpr (by constructor <;> linarith [(abs_le.mp diff).1,
    (abs_le.mp diff).2, (abs_le.mp (hbw x)).1, (abs_le.mp (hbw x)).2]))

end MeasureTheory
