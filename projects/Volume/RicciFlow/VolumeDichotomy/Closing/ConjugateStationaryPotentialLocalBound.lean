/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryRegularOscillation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A genuine local potential bound from calibrated growth and cubic tubes -/

noncomputable section
open Set Metric MeasureTheory
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The positive shift avoids imposing strict positivity of the calibrated
potential. This is a pointwise derivative estimate, including at its zero locus. -/
theorem shifted_sqrt_derivative_bound_of_growth
    {f : E → ℝ} {W C : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hC : 0 ≤ C) (hn : 0 ≤ f x - W)
    (growth : ‖fderiv ℝ f x‖ ^ 2 ≤ C * (f x - W)) :
    DifferentiableAt ℝ (fun y => Real.sqrt (f y - W + 1)) x ∧
      ‖fderiv ℝ (fun y => Real.sqrt (f y - W + 1)) x‖ ≤ Real.sqrt C / 2 := by
  have pos : 0 < f x - W + 1 := by linarith
  have den : 0 < 2 * Real.sqrt (f x - W + 1) := by positivity
  have derivative := ((hf.hasFDerivAt.sub_const W).add_const 1).sqrt pos.ne'
  have upper : ‖fderiv ℝ f x‖ ≤ Real.sqrt C * Real.sqrt (f x - W + 1) := by
    calc
      _ = Real.sqrt (‖fderiv ℝ f x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (C * (f x - W + 1)) := Real.sqrt_le_sqrt
        (growth.trans (mul_le_mul_of_nonneg_left (by linarith) hC))
      _ = _ := Real.sqrt_mul hC _
  refine ⟨derivative.differentiableAt, ?_⟩
  rw [derivative.fderiv, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr den)]
  rw [one_div, inv_mul_le_iff₀ den]
  nlinarith [upper]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- A single regular seed and the actual cubic spatial tube bound produce a
uniform bound for the potential throughout the regular part of the same ball.
No potential bound or boundary regularity is an input. -/
theorem exists_regular_ball_potential_bound_of_growth_and_cubic_tubes
    (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} {C δ : ℝ}
    (hδ : 0 < δ)
    (tube : ∀ r, 0 < r → r < δ → μ (thickening r S) < ⊤ ∧
      μ.real (thickening r S) ≤ C * r ^ 3)
    {c p : E} {R A W : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (hp : p ∈ ball c R \ S) {f : E → ℝ}
    (hf : ∀ x ∈ ball c R \ S, DifferentiableAt ℝ f x)
    (growth : ∀ x ∈ ball c R \ S,
      0 ≤ f x - W ∧ ‖fderiv ℝ f x‖ ^ 2 ≤ A * (f x - W)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ ball c R \ S, ‖f x‖ ≤ B := by
  let H : E → ℝ := fun x => Real.sqrt (f x - W + 1)
  let K := H p + 4 * (Real.sqrt A / 2) * R
  let B := |W| + K ^ 2 + 1
  have smoothH (x : E) (hx : x ∈ ball c R \ S) :=
    shifted_sqrt_derivative_bound_of_growth (hf x hx) hA (growth x hx).1 (growth x hx).2
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro q hq
  have oscillation := regular_ball_oscillation_of_cubic_tubes μ hδ tube hR
    (show 0 ≤ Real.sqrt A / 2 by positivity) hp hq
    (fun x hx => (smoothH x hx).1) (fun x hx => (smoothH x hx).2)
  have upper : H q ≤ K := by
    have absolute : |H q - H p| ≤ 4 * (Real.sqrt A / 2) * R := by
      simpa only [H, Real.dist_eq, abs_sub_comm] using oscillation
    have := (abs_le.mp absolute).2
    dsimp [K]
    linarith
  have sqBound : H q ^ 2 ≤ K ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) upper 2
  have identity : H q ^ 2 = f q - W + 1 :=
    Real.sq_sqrt (by linarith [(growth q hq).1])
  have lower := (growth q hq).1
  change |f q| ≤ B
  apply abs_le.mpr
  constructor
  · dsimp [B]
    nlinarith [neg_abs_le W, sq_nonneg K]
  · dsimp [B]
    nlinarith [le_abs_self W]

end RicciFlow.VolumeDichotomy.Closing
