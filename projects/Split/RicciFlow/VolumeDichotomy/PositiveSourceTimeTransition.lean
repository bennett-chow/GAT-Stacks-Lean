/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth one-dimensional tests for a distributional time inequality -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- A rising transition over the time interval from a to a + δ. -/
def positiveSourceTimeTransition (a δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t-a)/δ)

theorem positiveSourceTimeTransition_contDiff (a δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (positiveSourceTimeTransition a δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)

theorem positiveSourceTimeTransition_zero {a δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a) :
    positiveSourceTimeTransition a δ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le)

theorem positiveSourceTimeTransition_one {a δ t : ℝ} (hδ : 0 < δ) (ht : a + δ ≤ t) :
    positiveSourceTimeTransition a δ t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith))

theorem positiveSourceTimeTransition_deriv_nonneg {a δ t : ℝ} (hδ : 0 < δ) :
    0 ≤ deriv (positiveSourceTimeTransition a δ) t := by
  apply Monotone.deriv_nonneg
  exact fun x y hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) hδ.le)

theorem positiveSourceTimeTransition_deriv_zero {a δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∉ Icc a (a + δ)) : deriv (positiveSourceTimeTransition a δ) t = 0 := by
  rcases lt_or_ge t a with h | h
  · have he : positiveSourceTimeTransition a δ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with x hx using positiveSourceTimeTransition_zero hδ hx.le
    exact he.deriv_eq.trans (deriv_const t 0)
  · have hh : a + δ < t := lt_of_not_ge fun hx => ht ⟨h,hx⟩
    have he : positiveSourceTimeTransition a δ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hh] with x hx using positiveSourceTimeTransition_one hδ hx.le
    exact he.deriv_eq.trans (deriv_const t 1)

/-- The derivative of a single transition has total mass one on any
interval containing its active transition band. -/
theorem positiveSourceTimeTransition_integral_deriv {a δ l h : ℝ} (hδ : 0 < δ)
    (hla : l ≤ a) (hah : a + δ ≤ h) :
    (∫ t in Icc l h, deriv (positiveSourceTimeTransition a δ) t) = 1 := by
  have hsm := positiveSourceTimeTransition_contDiff a δ
  have hlh : l ≤ h := by linarith
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlh,
    intervalIntegral.integral_deriv_eq_sub (fun t _ => (hsm.differentiable (by simp)) t)
      ((contDiff_infty_iff_deriv.mp hsm).2.continuous.intervalIntegrable _ _),
    positiveSourceTimeTransition_one hδ hah,positiveSourceTimeTransition_zero hδ hla,sub_zero]

end RicciFlow.VolumeDichotomy
