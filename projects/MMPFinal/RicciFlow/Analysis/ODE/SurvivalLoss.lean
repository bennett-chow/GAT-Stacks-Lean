/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.SurvivalMeasurability
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Integrated loss of an actual survival factor

The pointwise scalar loss identity is converted to a nonnegative integral.
Tonelli gives the spacetime identity without a global killing-rate bound.
Domination of the current surviving marginals then bounds total loss by
the prescribed Eulerian killing costs.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ODE
/-- The exact scalar loss as a nonnegative integral on a forward interval. -/
theorem ofReal_survival_loss_eq_lintegral
    {k : ℝ → ℝ} (hk : Continuous k) {t : ℝ} (ht : 0 ≤ t)
    (hn : ∀ s ∈ Set.Icc 0 t, 0 ≤ k s) :
    ENNReal.ofReal (1 - survivalWeight k t) =
      ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (k s * survivalWeight k s) := by
  rw [← integral_rate_mul_survivalWeight hk, intervalIntegral.integral_of_le ht]
  apply ofReal_integral_eq_lintegral_ofReal
  · exact ((hk.mul (continuous_survivalWeight hk)).intervalIntegrable 0 t).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (hn s ⟨hs.1.le, hs.2⟩) (survivalWeight_pos k s).le

/-- Tonelli integrates the actual scalar loss over all initial points. -/
theorem lintegral_survival_loss_eq_spacetime
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [SFinite μ]
    {k : ℝ × A → ℝ} (hk : Measurable k) (hkc : ∀ x, Continuous (fun s => k (s, x)))
    {t : ℝ} (ht : 0 ≤ t) (hn : ∀ s ∈ Set.Icc 0 t, ∀ x, 0 ≤ k (s, x)) :
    (∫⁻ x, ENNReal.ofReal (1 - survivalWeight (fun s => k (s, x)) t) ∂μ) =
      ∫⁻ s in Set.Ioc 0 t, ∫⁻ x,
        ENNReal.ofReal (k (s, x) * survivalWeight (fun u => k (u, x)) s) ∂μ := by
  have hw := measurable_survivalWeight_parameter hk
  have hf := ((hk.mul hw).ennreal_ofReal).comp measurable_swap
  calc
    _ = ∫⁻ x, (∫⁻ s in Set.Ioc 0 t,
        ENNReal.ofReal (k (s, x) * survivalWeight (fun u => k (u, x)) s)) ∂μ := by
      apply lintegral_congr
      intro x
      exact ofReal_survival_loss_eq_lintegral (hkc x) ht (fun s hs => hn s hs x)
    _ = _ := lintegral_lintegral_swap hf.aemeasurable

/-- Current marginal domination controls the accumulated killing loss. -/
theorem lintegral_survival_loss_le_of_current_marginals
    {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (μ : Measure A) [SFinite μ] (ν : ℝ → Measure Z)
    (e : ℝ → A → Z) (K : ℝ → Z → ℝ)
    (he : ∀ s, Measurable (e s)) (hK : ∀ s, Measurable (K s))
    (hk : Measurable (fun p : ℝ × A => K p.1 (e p.1 p.2)))
    (hkc : ∀ x, Continuous (fun s => K s (e s x)))
    {t : ℝ} (ht : 0 ≤ t)
    (hKn : ∀ s ∈ Set.Icc 0 t, ∀ z, 0 ≤ K s z)
    (hdom : ∀ s ∈ Set.Icc 0 t,
      Measure.map (e s) (μ.withDensity (fun x =>
        ENNReal.ofReal (survivalWeight (fun u => K u (e u x)) s))) ≤ ν s) :
    (∫⁻ x, ENNReal.ofReal (1 - survivalWeight (fun s => K s (e s x)) t) ∂μ) ≤
      ∫⁻ s in Set.Ioc 0 t, ∫⁻ z, ENNReal.ofReal (K s z) ∂ν s := by
  rw [lintegral_survival_loss_eq_spacetime μ hk hkc ht
    (fun s hs x => hKn s hs (e s x))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsc : s ∈ Set.Icc 0 t := ⟨hs.1.le, hs.2⟩
  have hw : Measurable (fun x => ENNReal.ofReal
      (survivalWeight (fun u => K u (e u x)) s)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_survivalWeight_parameter hk).comp (measurable_const.prodMk measurable_id))
  have hc : Measurable (fun z => ENNReal.ofReal (K s z)) :=
    ENNReal.measurable_ofReal.comp (hK s)
  have hc' : Measurable (fun x => ENNReal.ofReal (K s (e s x))) := hc.comp (he s)
  have hEq : (∫⁻ z, ENNReal.ofReal (K s z)
      ∂Measure.map (e s) (μ.withDensity (fun x =>
        ENNReal.ofReal (survivalWeight (fun u => K u (e u x)) s)))) =
      ∫⁻ x, ENNReal.ofReal (K s (e s x) * survivalWeight (fun u => K u (e u x)) s) ∂μ := by
    rw [lintegral_map' hc.aemeasurable (he s).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul μ hw hc']
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (hKn s hsc (e s x))]
    exact mul_comm (G := ℝ≥0∞) _ _
  rw [← hEq]
  exact lintegral_mono' (hdom s hsc) (fun _ => le_rfl)
end ODE

