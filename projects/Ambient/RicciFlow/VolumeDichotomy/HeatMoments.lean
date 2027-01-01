/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact heat means from translated positive square estimates

In the heat-coordinate exhaustion argument, a bound for every translated square
`(H - b)²` has an error independent of the translation `b`. This already forces
the exact caloric mean; no separate signed exhaustion or uniform integrability
of signed Dirichlet solutions is needed. The positive supersolution comparison
producing the translated-square bounds remains a geometric input.
-/

noncomputable section
open MeasureTheory

namespace RicciFlow.VolumeDichotomy

/-- On a probability space, translated-square upper bounds with an error
independent of the translation force the exact mean and centered variance bound.
Integrability of `H` is derived from the two translations zero and one. -/
theorem translated_square_bounds_force_mean {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (H : X → ℝ) {a K : ℝ}
    (hi : ∀ b : ℝ, Integrable (fun x => (H x - b) ^ 2) μ)
    (hbound : ∀ b : ℝ, (∫ x, (H x - b) ^ 2 ∂μ) ≤ (a - b) ^ 2 + K) :
    Integrable H μ ∧ (∫ x, H x ∂μ) = a ∧
      Integrable (fun x => (H x - a) ^ 2) μ ∧
        (∫ x, (H x - a) ^ 2 ∂μ) ≤ K := by
  have hi0 : Integrable (fun x => (H x) ^ 2) μ := by simpa using hi 0
  have hH : Integrable H μ := by
    convert (((hi0.sub (hi 1)).add (integrable_const (1 : ℝ))).div_const 2) using 1
    ext x
    dsimp
    ring
  have hexpand (b : ℝ) : (∫ x, (H x - b) ^ 2 ∂μ) =
      (∫ x, (H x) ^ 2 ∂μ) - 2 * b * (∫ x, H x ∂μ) + b ^ 2 := by
    have heq : (fun x => (H x - b) ^ 2) =
        (fun x => (H x) ^ 2 - 2 * b * H x + b ^ 2) := by
      ext x
      ring
    rw [heq, integral_add (f := fun x => (H x) ^ 2 - 2 * b * H x)
      (hi0.sub (hH.const_mul (2 * b))) (integrable_const (b ^ 2)),
      integral_sub hi0 (hH.const_mul (2 * b)), integral_const_mul]
    simp
  have hlinear (b : ℝ) :
      2 * b * (a - (∫ x, H x ∂μ)) ≤ a ^ 2 + K - (∫ x, (H x) ^ 2 ∂μ) := by
    have h := hbound b
    rw [hexpand b] at h
    nlinarith
  have hmean : (∫ x, H x ∂μ) = a := by
    by_contra hne
    have hd : a - (∫ x, H x ∂μ) ≠ 0 := sub_ne_zero.mpr (fun h => hne h.symm)
    let b := (a ^ 2 + K - (∫ x, (H x) ^ 2 ∂μ) + 1) /
      (2 * (a - (∫ x, H x ∂μ)))
    have hb : 2 * b * (a - (∫ x, H x ∂μ)) =
        a ^ 2 + K - (∫ x, (H x) ^ 2 ∂μ) + 1 := by
      dsimp [b]
      field_simp [hd]
    have h := hlinear b
    rw [hb] at h
    linarith
  refine ⟨hH, hmean, hi a, ?_⟩
  simpa using hbound a

end RicciFlow.VolumeDichotomy
