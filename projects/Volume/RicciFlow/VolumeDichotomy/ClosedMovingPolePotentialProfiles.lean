/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Ring

/-! # Continuous weighted potential and squared potential at varying positive ages -/
noncomputable section
open Filter
namespace RicciFlow.VolumeDichotomy

/-- Both logarithmic moments, including their four-pi normalization, extend continuously
as weighted density profiles at a strict time gap. The physical density may vanish. -/
theorem closedKernel_first_and_second_potential_profiles (d s : ℝ) :
    let A (T : ℝ) := d / 2 * Real.log (4 * Real.pi * (T - s))
    let G (T z : ℝ) := -Real.log z - A T
    let w₁ (p : ℝ × ℝ) := Real.negMulLog p.2 - A p.1 * p.2
    let w₂ (p : ℝ × ℝ) :=
      (-2 * (Real.sqrt p.2 * Real.log (Real.sqrt p.2)) - A p.1 * Real.sqrt p.2) ^ 2
    (∀ T, s < T → ∀ z, ContinuousAt w₁ (T, z) ∧ ContinuousAt w₂ (T, z)) ∧
    (∀ T, Continuous (fun z => w₁ (T, z)) ∧ Continuous (fun z => w₂ (T, z))) ∧
    ∀ T z, 0 ≤ z → w₁ (T, z) = z * G T z ∧ w₂ (T, z) = z * (G T z) ^ 2 := by
  intro A G w₁ w₂
  have ent := Real.continuous_negMulLog.comp (continuous_snd (X := ℝ) (Y := ℝ))
  have rt := Real.continuous_sqrt.comp (continuous_snd (X := ℝ) (Y := ℝ))
  have rootLog := Real.continuous_mul_log.comp rt
  refine ⟨?_, ?_, ?_⟩
  · intro T ht z
    have hn : ContinuousAt (fun p : ℝ × ℝ => A p.1) (T, z) := by
      apply continuousAt_const.mul
      apply ContinuousAt.log
        (continuousAt_const.mul (continuous_fst.continuousAt.sub continuousAt_const))
      exact (mul_pos (by positivity) (sub_pos.mpr ht)).ne'
    exact ⟨ent.continuousAt.sub (hn.mul continuous_snd.continuousAt),
      ((continuousAt_const.mul rootLog.continuousAt).sub (hn.mul rt.continuousAt)).pow 2⟩
  · intro T
    constructor
    · change Continuous (fun z : ℝ => Real.negMulLog z - A T * z)
      exact Real.continuous_negMulLog.sub ((continuous_const (y := A T)).mul continuous_id)
    · change Continuous (fun z : ℝ =>
        ((-2 : ℝ) * (Real.sqrt z * Real.log (Real.sqrt z)) - A T * Real.sqrt z) ^ 2)
      have first := (continuous_const (y := (-2 : ℝ))).mul
        (Real.continuous_mul_log.comp Real.continuous_sqrt)
      have second := (continuous_const (y := A T)).mul Real.continuous_sqrt
      exact (first.sub second).pow 2
  · intro T z hz
    constructor
    · dsimp only [w₁, G, Real.negMulLog_def]
      ring
    · dsimp only [w₂, G]
      rw [Real.log_sqrt hz]
      calc
        _ = (Real.sqrt z * (-Real.log z - A T)) ^ 2 := by ring
        _ = _ := by rw [mul_pow, Real.sq_sqrt hz]

end RicciFlow.VolumeDichotomy
