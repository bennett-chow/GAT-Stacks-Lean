/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceSaturationProfile
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Removing the bounded exponential saturation -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

theorem positiveSourceSaturation_abs_le_input {L z : ℝ} (hL : 0 < L) (hz : 0 ≤ z) :
    |positiveSourceSaturation L z| ≤ |z| := by
  rw [abs_of_nonneg (positiveSourceSaturation_mem_Icc hL hz).1, abs_of_nonneg hz]
  exact positiveSourceSaturation_le_input hL z

/-- The true bounded values tend to the original value as `L=n+1` increases. -/
theorem tendsto_positiveSourceSaturation_input (z : ℝ) :
    Tendsto (fun n : ℕ => positiveSourceSaturation ((n : ℝ)+1) z) atTop (𝓝 z) := by
  let s := fun n : ℕ => 1/((n : ℝ)+1)
  have hs : Tendsto s atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun n => show 0 < 1/((n : ℝ)+1) by positivity)⟩
  have hd : HasDerivAt (fun w : ℝ => 1-Real.exp (-z*w)) z 0 := by
    simpa only [Function.comp_def, Pi.sub_def, neg_mul, mul_zero, Real.exp_zero,
      mul_one, one_mul, zero_sub, neg_neg] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      ((Real.hasDerivAt_exp (-z*0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul (-z)))
  have hl := hd.tendsto_slope_zero_right.comp hs
  simpa [Function.comp_def,s,positiveSourceSaturation,smul_eq_mul,div_eq_mul_inv] using hl

/-- The positive source multiplier tends to one at every finite input. -/
theorem tendsto_positiveSourceSaturationSlope_one (z : ℝ) :
    Tendsto (fun n : ℕ => positiveSourceSaturationSlope ((n : ℝ)+1) z) atTop (𝓝 1) := by
  have hz : Tendsto (fun n : ℕ => -z/((n : ℝ)+1)) atTop (𝓝 (0 : ℝ)) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (-z)
  simpa [positiveSourceSaturationSlope, Function.comp_def] using
    Real.continuous_exp.continuousAt.tendsto.comp hz

/-- A genuine potential profile is eventually one at every fixed finite
potential value as the cutoff radius increases through `n+1`. -/
theorem positiveSourceSaturation_profile_cutoff_tendsto_one
    {χ : ℝ → ℝ} (hone : ∀ z ≤ (1 : ℝ), χ z = 1) (z : ℝ) :
    Tendsto (fun n : ℕ => χ (z/((n : ℝ)+1))) atTop (𝓝 1) := by
  obtain ⟨N,hN⟩ := exists_nat_ge z
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  symm
  apply hone
  apply (div_le_one (by positivity : 0 < (n : ℝ)+1)).mpr
  calc
    z ≤ (N : ℝ) := hN
    _ ≤ (n : ℝ) := by exact_mod_cast hn
    _ ≤ (n : ℝ)+1 := by linarith

end RicciFlow.VolumeDichotomy
