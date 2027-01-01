/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StepReparametrize
import RicciFlow.Analysis.Elliptic.WeakNode

/-! # Recovering a full step from an affine path of initial values -/

open Filter Set

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {μ : Measure X} [μ.IsOpenPosMeasure]
  {g v w u : X → ℝ} {h t D : ℝ}

/-- The half-step and the desired shorter step end in the same
class. Comparison gives a bound for the change of input on restoring
the full step. Only the half-step discrepancy needs a bound. -/
theorem SolvesExponentialStep.segment_error [OpensMeasurableSpace X]
    (half : SolvesExponentialStep P m μ ((1 - 1 / 2) * h)
      (fun x => (1 - 1 / 2) * g x + (1 / 2) * v x) w)
    (step : SolvesExponentialStep P m μ ((1 - t) * h)
      (fun x => (1 - t) * g x + t * v x) u)
    (fixed : IsLocalFixedMass P m) (hh : 0 < h) (ht : 0 < t) (small : t ≤ 1 / 2)
    (mg : Measurable g) (mv : Measurable v) (gap : ∀ x, |w x - v x| ≤ D) (x : X) :
    |restoredInput t (fun y => (1 - t) * g y + t * v y) u x - g x| ≤ 4 * t * D := by
  have one : t < 1 := by linarith
  have pos := sub_pos.mpr one
  have mw := (fixed.continuous _ half.1).measurable
  have base : SolvesExponentialStep P m μ h (fun y => g y + v y - w y) w := by
    convert half.restore hh (by norm_num) using 1
    funext y
    simp only [restoredInput]
    ring
  have diff : |u x - w x| ≤ D := by
    refine step.abs_sub_le (base.shorten hh one) fixed (mul_pos pos hh)
      ((measurable_const.mul mg).add (measurable_const.mul mv))
      ((measurable_const.mul ((mg.add mv).sub mw)).add (measurable_const.mul mw))
      (Eventually.of_forall fun y => ?_) x
    rw [show (1 - t) * g y + t * v y - ((1 - t) * (g y + v y - w y) + t * w y) =
      (1 - 2 * t) * (w y - v y) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * t)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (gap y)
  have cost := (_root_.abs_sub_le (u x) (w x) (v x)).trans (add_le_add diff (gap x))
  have id : restoredInput t (fun y => (1 - t) * g y + t * v y) u x - g x =
      t * (v x - u x) / (1 - t) := by
    unfold restoredInput
    field_simp
    ring
  rw [id, abs_div, abs_mul, abs_of_pos ht, abs_of_pos pos, abs_sub_comm, div_le_iff₀ pos]
  have hd := (abs_nonneg _).trans (gap x)
  nlinarith [mul_le_mul_of_nonneg_left cost ht.le,
    mul_le_mul_of_nonneg_left small (show 0 ≤ t * D by positivity)]

/-- Data along an affine segment suffice even when the initial
potential does not belong to the final admissible class. -/
theorem IsWeaklyContinuousMass.solve_of_segment [BorelSpace X] [HasOuterApproxClosed X]
    (weak : IsWeaklyContinuousMass P m) (fixed : IsLocalFixedMass P m)
    (hh : 0 < h) (mg : Measurable g) (mv : Measurable v)
    (bd : ∀ w ∈ P, ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |w x - v x| ≤ D)
    (short : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ u, SolvesExponentialStep P m μ ((1 - t) * h)
      (fun x => (1 - t) * g x + t * v x) u) :
    ∃! u, SolvesExponentialStep P m μ h g u := by
  obtain ⟨w, half⟩ := short (1 / 2) (by norm_num) le_rfl
  obtain ⟨D, hd, gap⟩ := bd w half.1
  suffices ∃ u, SolvesExponentialStep P m μ h g u by
    obtain ⟨u, sol⟩ := this
    exact ⟨u, sol, fun _ other => other.unique sol fixed hh mg⟩
  apply weak.solve_of_approximation fixed hh
  intro ε he
  let t := min (1 / 2) (ε / (4 * (D + 1)))
  have ht : 0 < t := by unfold t; positivity
  have small : t ≤ 1 / 2 := min_le_left _ _
  obtain ⟨u, step⟩ := short t ht small
  refine ⟨_, u, ?_, ?_, step.restore hh (by linarith)⟩
  · have mu := (fixed.continuous _ step.1).measurable
    exact (((measurable_const.mul mg).add (measurable_const.mul mv)).sub
      (measurable_const.mul mu)).div_const _
  refine Eventually.of_forall fun x =>
    (half.segment_error step fixed hh ht small mg mv gap x).trans ?_
  have le := (le_div_iff₀ (by positivity : 0 < 4 * (D + 1))).mp
    (show t ≤ ε / (4 * (D + 1)) from min_le_right _ _)
  linarith

end MeasureTheory
