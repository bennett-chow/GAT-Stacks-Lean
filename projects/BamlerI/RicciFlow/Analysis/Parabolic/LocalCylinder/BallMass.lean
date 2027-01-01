/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Actual weighted mass on a Euclidean ball -/
set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The actual reference unit-ball volume for the chosen additive Haar measure. -/
def unitBallVolume (μ : Measure E) : ℝ := (μ (ball (0 : E) 1)).toReal

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The actual unit-ball volume is strictly positive and finite. -/
theorem unitBallVolume_pos (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < unitBallVolume μ :=
  ENNReal.toReal_pos (ne_of_gt (measure_ball_pos μ 0 (by norm_num))) measure_ball_lt_top.ne

/-- A positive lower value and density on an actual ball force the expected
volume-scaled mass lower bound. The mass is a nonnegative Lebesgue integral,
so finiteness cannot be hidden by a nonintegrable Bochner integral convention. -/
theorem weighted_ball_mass_lower_bound
    (μ : Measure E) [μ.IsAddHaarMeasure] (f ρ : E → ℝ)
    {x : E} {δ v m₀ M₀ : ℝ} {S : Set E}
    (hδ : 0 < δ) (hv : 0 ≤ v) (hm₀ : 0 ≤ m₀) (hM₀ : 0 ≤ M₀)
    (hsub : ball x δ ⊆ S)
    (hf : ∀ y ∈ ball x δ, v ≤ f y)
    (hρ : ∀ y ∈ ball x δ, m₀ ≤ ρ y)
    (hmass : ∫⁻ y in S, ENNReal.ofReal (f y * ρ y) ∂μ ≤ ENNReal.ofReal M₀) :
    v * m₀ * (δ ^ Module.finrank ℝ E * unitBallVolume μ) ≤ M₀ := by
  have hlow : ENNReal.ofReal (v * m₀) * μ (ball x δ) ≤
      ∫⁻ y in S, ENNReal.ofReal (f y * ρ y) ∂μ := by
    calc
      _ = ∫⁻ _y in ball x δ, ENNReal.ofReal (v * m₀) ∂μ := by simp
      _ ≤ ∫⁻ y in ball x δ, ENNReal.ofReal (f y * ρ y) ∂μ := by
        apply setLIntegral_mono' measurableSet_ball
        intro y hy
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul (hf y hy) (hρ y hy) hm₀ (hv.trans (hf y hy))
      _ ≤ _ := lintegral_mono_set hsub
  rw [μ.addHaar_ball_of_pos x hδ] at hlow
  have hvol : μ (ball (0 : E) 1) = ENNReal.ofReal (unitBallVolume μ) :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  rw [hvol, ← ENNReal.ofReal_mul (pow_nonneg hδ.le _),
    ← ENNReal.ofReal_mul (mul_nonneg hv hm₀)] at hlow
  exact (ENNReal.ofReal_le_ofReal_iff hM₀).1 (hlow.trans hmass)

end RicciFlow.Analysis.Parabolic.LocalCylinder
