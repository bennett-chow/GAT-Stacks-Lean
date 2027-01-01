/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Euclidean.RadialEnergy
import RicciFlow.Analysis.Calculus.MonotoneNullPreimage

/-! # Null exceptional values contribute no radial gradient energy -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Metric
open scoped NNReal
namespace RicciFlow.Analysis.Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- An antitone Lipschitz radial function has zero actual gradient almost
everywhere above a null set of values, even if its spatial preimage has volume. -/
theorem ae_gradient_comp_norm_eq_zero_on_preimage_null
    (μ : Measure E) [μ.IsAddHaarMeasure] {φ : ℝ → ℝ} {C : ℝ≥0}
    (hφ : LipschitzWith C φ) (ha : Antitone φ) {N : Set ℝ}
    (hN : MeasurableSet N) (hN0 : volume N = 0) :
    ∀ᵐ x ∂μ, φ ‖x‖ ∈ N → gradient (fun y : E => φ ‖y‖) x = 0 := by
  have hz := Integration.Measure.ae_norm_of_ae μ
    (antitone_ae_deriv_eq_zero_on_preimage_null ha hN hN0)
  filter_upwards [hz, ae_norm_gradient_comp_norm μ hφ] with x hx hg hn
  apply norm_eq_zero.mp
  rw [hg, hx hn, abs_zero]

/-- Removing the preimage of exceptional null values preserves the entire
radial Dirichlet energy. Positive-volume plateaux are explicitly included. -/
theorem integral_gradient_comp_norm_sq_restrict_compl_null
    (μ : Measure E) [μ.IsAddHaarMeasure] {φ : ℝ → ℝ} {C : ℝ≥0}
    (hφ : LipschitzWith C φ) (ha : Antitone φ) {N : Set ℝ}
    (hN : MeasurableSet N) (hN0 : volume N = 0) :
    (∫ x in {x : E | φ ‖x‖ ∉ N}, ‖gradient (fun y : E => φ ‖y‖) x‖ ^ 2 ∂μ) =
      ∫ x, ‖gradient (fun y : E => φ ‖y‖) x‖ ^ 2 ∂μ := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [ae_gradient_comp_norm_eq_zero_on_preimage_null μ hφ ha hN hN0]
    with x hx hn
  have hmem : φ ‖x‖ ∈ N := by simpa using hn
  rw [hx hmem]
  simp

/-- The exact polar energy may be restricted to radii with nonexceptional
values, without discarding any plateau or critical-value energy. -/
theorem integral_gradient_comp_norm_sq_eq_integral_good_radii
    (μ : Measure E) [μ.IsAddHaarMeasure] {φ : ℝ → ℝ} {C : ℝ≥0}
    (hφ : LipschitzWith C φ) (ha : Antitone φ) {N : Set ℝ}
    (hN : MeasurableSet N) (hN0 : volume N = 0) :
    (∫ x, ‖gradient (fun y : E => φ ‖y‖) x‖ ^ 2 ∂μ) =
      (Module.finrank ℝ E : ℝ) * μ.real (ball 0 1) *
        ∫ r in Ioi (0 : ℝ) ∩ {r | φ r ∉ N},
          r ^ (Module.finrank ℝ E - 1) * deriv φ r ^ 2 := by
  rw [integral_gradient_comp_norm_sq μ hφ]
  congr 1
  have he : (∫ r in {r | φ r ∉ N}, r ^ (Module.finrank ℝ E - 1) * deriv φ r ^ 2
      ∂volume.restrict (Ioi 0)) =
      ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * deriv φ r ^ 2 := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ae_mono Measure.restrict_le_self
      (antitone_ae_deriv_eq_zero_on_preimage_null ha hN hN0)] with r hr hn
    have hmem : φ r ∈ N := by simpa using hn
    rw [hr hmem]
    simp
  have hm : MeasurableSet {r | φ r ∉ N} := hN.compl.preimage hφ.continuous.measurable
  rw [Measure.restrict_restrict hm, inter_comm] at he
  exact he.symm

end RicciFlow.Analysis.Euclidean
