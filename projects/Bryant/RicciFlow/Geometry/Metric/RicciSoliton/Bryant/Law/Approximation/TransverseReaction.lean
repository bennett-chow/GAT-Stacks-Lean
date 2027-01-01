/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.CylinderReaction

/-! # The transverse part of the Brendle reaction

Expanding the squared norm of Ricci produces a nonnegative square. This keeps
the coefficient of the quadratic term small without differentiating the trace.
-/

noncomputable section
open scoped BigOperators
namespace BryantBlueprint

/-- The error made by testing the transverse scalar part against the deviation.
The identity `3 Ric = T + R P` is the only relation required of the two matrices. -/
theorem transverseReaction_lower {R N : ℝ} {T Ric : FrameMatrix}
    (hR : 0 ≤ R) (hR₁ : R ≤ 1) (hN : 0 ≤ N)
    (hRC : ∀ a b, 3 * Ric a b = T a b + R * transverseMatrix R a b)
    (hT : ∀ a b, |T a b| ≤ N) (hN₂ : frameInner T T = N ^ 2) :
    -(N^3 + R^4*N) ≤
      (2*frameInner Ric Ric - 2/3*R^2)*frameInner (transverseMatrix R) T := by
  let P := transverseMatrix R
  let Z := frameInner P T
  have hsum : 9*frameInner Ric Ric = frameInner T T + 2*R*Z + R^2*frameInner P P := by
    have hterm (a b) : 9*(Ric a b * Ric a b) = T a b*T a b +
        2*R*(P a b*T a b) + R^2*(P a b*P a b) := by
      have h := hRC a b
      change 3*Ric a b = T a b + R*P a b at h
      nlinarith only [congrArg (fun z : ℝ => z^2) h]
    dsimp only [frameInner, Z]
    simp only [Finset.mul_sum, hterm, Finset.sum_add_distrib]
  have hZ : |Z| ≤ 4*N := by
    rw [show Z = _ from frameInner_transverse T R]
    have hs : |∑ i : Fin 3, T i.succ i.succ| ≤ 3*N := by
      apply (Finset.abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ _ : Fin 3, N := Finset.sum_le_sum fun i _ => hT i.succ i.succ
        _ = _ := by simp
    have h := abs_add_le (R*T 0 0) (∑ i : Fin 3, T i.succ i.succ)
    rw [abs_mul, abs_of_nonneg hR] at h
    linarith only [h, hs, mul_le_mul hR₁ (hT 0 0) (abs_nonneg _) zero_le_one]
  change _ ≤ (2*frameInner Ric Ric-2/3*R^2)*Z
  have h₁ : 9*((2*frameInner Ric Ric-2/3*R^2)*Z) =
      2*N^2*Z + 4*R*Z^2 + 2*R^4*Z := by
    rw [hN₂, show frameInner P P = _ from frameInner_transverse_self R] at hsum
    linear_combination 2*Z*hsum
  have hl := (abs_le.mp hZ).1
  nlinarith only [h₁, mul_le_mul_of_nonneg_left hl (sq_nonneg N),
    mul_le_mul_of_nonneg_left hl (pow_nonneg hR 4),
    mul_nonneg hR (sq_nonneg Z), pow_nonneg hN 3, mul_nonneg (pow_nonneg hR 4) hN]

/-- Bound for contractions of componentwise errors in four dimensions. -/
theorem frameInner_source_bound {E T : FrameMatrix} {S N : ℝ}
    (hS : 0 ≤ S) (hE : ∀ a b, |E a b| ≤ S) (hT : ∀ a b, |T a b| ≤ N) :
    |frameInner E T| ≤ 16*S*N := by
  unfold frameInner
  have hF (a) : |∑ b, E a b*T a b| ≤ 4*(S*N) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _ : Fin 4, S*N := Finset.sum_le_sum fun b _ => by
        rw [abs_mul]
        exact mul_le_mul (hE a b) (hT a b) (abs_nonneg _) hS
      _ = _ := by simp
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Fin 4, 4*(S*N) := Finset.sum_le_sum fun a _ => hF a
    _ = _ := by simp; ring

end BryantBlueprint
