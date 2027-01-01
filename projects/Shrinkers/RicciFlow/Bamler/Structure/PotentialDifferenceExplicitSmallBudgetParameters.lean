/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit continuous residual and Hessian tolerance -/

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Bamler.Structure

/-- An explicit common residual and Hessian tolerance, independent of geometric data. -/
def potentialDifferenceExplicitSmallBudgetErrorTolerance (n : ℕ) (θ L ζ : ℝ) : ℝ :=
  let C := 2 + (Real.sqrt θ)⁻¹ *
    (1 + Real.sqrt (L - θ) * Real.sqrt (n : ℝ))
  min 1 ((ζ / C) ^ 2)

/-- The explicit tolerance controls the complete numerical small-budget expression. -/
theorem potentialDifferenceExplicitSmallBudgetErrorTolerance_spec
    (n : ℕ) (θ L : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    let ρ := potentialDifferenceExplicitSmallBudgetErrorTolerance n θ L ζ
    0 < ρ ∧ ρ ≤ 1 ∧ (Real.sqrt θ)⁻¹ *
      (ρ + Real.sqrt (L - θ) * Real.sqrt ((n : ℝ) * ρ)) + ρ ≤ ζ := by
  dsimp only
  let u := (Real.sqrt θ)⁻¹
  let v := Real.sqrt (L - θ) * Real.sqrt (n : ℝ)
  let C := 2 + u * (1 + v)
  let ρ := min 1 ((ζ / C) ^ 2)
  have hu : 0 ≤ u := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hv : 0 ≤ v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hρ : 0 < ρ := lt_min zero_lt_one (sq_pos_of_pos (div_pos hζ hC))
  have hρone : ρ ≤ 1 := min_le_left _ _
  have hρsqrt : ρ ≤ Real.sqrt ρ := Real.le_sqrt_self_iff.mpr hρone
  have hroot : Real.sqrt ρ ≤ ζ / C := by
    have hb := Real.sqrt_le_sqrt (min_le_right (1 : ℝ) ((ζ / C) ^ 2))
    rw [Real.sqrt_sq (div_pos hζ hC).le] at hb
    exact hb
  have hscaled : C * Real.sqrt ρ ≤ ζ := by
    simpa only [mul_comm] using (le_div_iff₀ hC).mp hroot
  refine ⟨hρ, hρone, ?_⟩
  change u * (ρ + Real.sqrt (L - θ) * Real.sqrt ((n : ℝ) * ρ)) + ρ ≤ ζ
  calc
    _ = (u + 1) * ρ + u * v * Real.sqrt ρ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n)]
      dsimp only [v]
      ring
    _ ≤ (u + 1) * Real.sqrt ρ + u * v * Real.sqrt ρ :=
      add_le_add (mul_le_mul_of_nonneg_left hρsqrt (add_nonneg hu zero_le_one)) le_rfl
    _ ≤ ((u + 1) * Real.sqrt ρ + u * v * Real.sqrt ρ) + Real.sqrt ρ :=
      le_add_of_nonneg_right (Real.sqrt_nonneg _)
    _ = C * Real.sqrt ρ := by dsimp only [C]; ring
    _ ≤ ζ := hscaled

/-- Joint continuity on the natural positive time-gap domain. -/
theorem continuousOn_potentialDifferenceExplicitSmallBudgetErrorTolerance (n : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ =>
      potentialDifferenceExplicitSmallBudgetErrorTolerance n z.1 z.2.1 z.2.2)
      {z | 0 < z.1} := by
  have hθ : ContinuousOn (fun z : ℝ × ℝ × ℝ => z.1) {z | 0 < z.1} :=
    continuous_fst.continuousOn
  have hL : ContinuousOn (fun z : ℝ × ℝ × ℝ => z.2.1) {z | 0 < z.1} :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hζ : ContinuousOn (fun z : ℝ × ℝ × ℝ => z.2.2) {z | 0 < z.1} :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hu := hθ.sqrt.inv₀ (fun z hz => ne_of_gt (Real.sqrt_pos.mpr hz))
  let C := fun z : ℝ × ℝ × ℝ => 2 + (Real.sqrt z.1)⁻¹ *
    (1 + Real.sqrt (z.2.1 - z.1) * Real.sqrt (n : ℝ))
  have hC : ContinuousOn C {z | 0 < z.1} :=
    continuousOn_const.add (hu.mul
      (continuousOn_const.add ((hL.sub hθ).sqrt.mul continuousOn_const)))
  have hCpos (z : ℝ × ℝ × ℝ) : 0 < C z := by
    dsimp only [C]
    positivity
  exact continuousOn_const.inf ((hζ.div hC (fun z _ => (hCpos z).ne')).pow 2)

end RicciFlow.Bamler.Structure
