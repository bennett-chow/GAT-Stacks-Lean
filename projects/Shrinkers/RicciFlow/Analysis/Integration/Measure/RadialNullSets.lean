/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # Almost-everywhere radial statements under actual Haar measure -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
namespace RicciFlow.Analysis.Integration.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- A property holding at Lebesgue-almost every radius holds at the norm of
Haar-almost every point of a nonzero finite-dimensional normed space. -/
theorem ae_norm_of_ae (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ → Prop}
    (hp : ∀ᵐ r ∂volume, p r) : ∀ᵐ x ∂μ, p ‖x‖ := by
  classical
  let f (r : ℝ) : ℝ := if p r then 0 else 1
  have hz : (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) • f r)
      =ᵐ[volume.restrict (Ioi 0)] 0 := by
    filter_upwards [ae_mono Measure.restrict_le_self hp] with r hr
    simp [f, hr]
  have hi : Integrable (fun x : E => f ‖x‖) μ :=
    (integrable_fun_norm_addHaar μ).mpr ((integrable_zero _ _ _).congr hz.symm)
  have hint : (∫ x, f ‖x‖ ∂μ) = 0 := by
    rw [integral_fun_norm_addHaar μ, integral_congr_ae hz]
    simp
  have hnonneg (x : E) : 0 ≤ f ‖x‖ := by simp [f]; split <;> norm_num
  have ha := (integral_eq_zero_iff_of_nonneg hnonneg hi).mp hint
  filter_upwards [ha] with x hx
  by_contra hn
  simp [f, hn] at hx

end RicciFlow.Analysis.Integration.Measure
